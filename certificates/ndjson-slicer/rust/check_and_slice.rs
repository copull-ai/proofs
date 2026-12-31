// SPDX-License-Identifier: MIT
// Copyright (c) 2026 Natsuki Yamaguchi ("Copull")
// https://copull.ai | https://github.com/copull-ai/proofs
#![forbid(unsafe_code)]

//! Two-pass streaming companion for compact Lean export format 3.1.0.
//! Reads stdin, never uncompresses to a file and has no foreign interface.
//! Bind an independently authenticated request to its input, then compare
//! plan and output digests before using a projection with the logic checker.

use core_step::{Fault, Replay, LIMIT, START};
use export_cone_slicer as core_step;
use std::collections::BTreeMap;
use std::env;
use std::error::Error;
use std::fs::File;
use std::io::{self, BufRead, BufReader, BufWriter, Read, Write};
use std::str;

type Result<T> = std::result::Result<T, Box<dyn Error>>;
const MAX_LINE: usize = 16_777_216;
const NAME: usize = 0;
const LEVEL: usize = 1;
const EXPR: usize = 2;
const DECL: usize = 3;
const HEADER: usize = 4;
const ORIGIN: [u32; 4] = [1, 1, 0, 0];

fn checked<T>(v: std::result::Result<T, Fault>) -> Result<T> {
    v.map_err(|e| format!("transition or address error {e:?}").into())
}

fn zeros<T: Default + Clone>(len: usize) -> Result<Vec<T>> {
    let mut a = Vec::new();
    a.try_reserve_exact(len)?;
    a.resize(len, T::default());
    Ok(a)
}

// SHA-256 for byte identity. Authentication of the expected digest remains external.
#[derive(Clone)]
struct Digest {
    h: [u32; 8],
    bytes: u64,
    buf: [u8; 64],
}
impl Digest {
    fn new() -> Self {
        Self {
            h: [
                0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
                0x5be0cd19,
            ],
            bytes: 0,
            buf: [0; 64],
        }
    }

    fn compress(h: &mut [u32; 8], block: &[u8]) {
        const K: [u32; 64] = [
            0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
            0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
            0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
            0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
            0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
            0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
            0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
            0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
            0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
            0xc67178f2,
        ];
        let mut words = [0u32; 64];
        for (x, p) in words.iter_mut().zip(block.as_chunks::<4>().0.iter()) {
            *x = u32::from_be_bytes(*p);
        }
        for i in 16..64 {
            let x = words[i - 15];
            let y = words[i - 2];
            let u = x.rotate_right(7) ^ x.rotate_right(18) ^ (x >> 3);
            let v = y.rotate_right(17) ^ y.rotate_right(19) ^ (y >> 10);
            words[i] = words[i - 16]
                .wrapping_add(u)
                .wrapping_add(words[i - 7])
                .wrapping_add(v);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut t] = *h;
        for (w, k) in words.into_iter().zip(K) {
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ (!e & g);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let p = t
                .wrapping_add(s1)
                .wrapping_add(ch)
                .wrapping_add(k)
                .wrapping_add(w);
            let q = s0.wrapping_add(maj);
            (a, b, c, d, e, f, g, t) = (p.wrapping_add(q), a, b, c, d.wrapping_add(p), e, f, g);
        }
        for (v, w) in h.iter_mut().zip([a, b, c, d, e, f, g, t]) {
            *v = v.wrapping_add(w);
        }
    }

    fn update(&mut self, mut data: &[u8]) -> Result<()> {
        let start = (self.bytes & 63) as usize;
        self.bytes = self
            .bytes
            .checked_add(data.len() as u64)
            .filter(|&n| n <= u64::MAX / 8)
            .ok_or("digest input too long")?;
        if start != 0 {
            let n = data.len().min(64 - start);
            self.buf[start..start + n].copy_from_slice(&data[..n]);
            if start + n != 64 {
                return Ok(());
            }
            Self::compress(&mut self.h, &self.buf);
            data = &data[n..];
        }
        let (blocks, last) = data.as_chunks::<64>();
        for b in blocks {
            Self::compress(&mut self.h, b);
        }
        self.buf[..last.len()].copy_from_slice(last);
        Ok(())
    }

    fn hex(&self) -> String {
        let mut h = self.h;
        let mut block = self.buf;
        let used = (self.bytes & 63) as usize;
        block[used..].fill(0);
        block[used] = 128;
        if used >= 56 {
            Self::compress(&mut h, &block);
            block.fill(0);
        }
        block[56..].copy_from_slice(&(self.bytes * 8).to_be_bytes());
        Self::compress(&mut h, &block);
        h.iter().map(|w| format!("{w:08x}")).collect()
    }
}

// Byte offsets are retained only until the current line is consumed.
#[derive(Copy, Clone, PartialEq, Eq)]
enum Role {
    Name,
    Level,
    Expr,
    Owner,
    Member,
    Parameter,
    Type,
    Value,
    Id(usize),
}
impl Role {
    fn table(self) -> usize {
        match self {
            Self::Id(k) => k,
            Self::Level => LEVEL,
            Self::Expr | Self::Type | Self::Value => EXPR,
            _ => NAME,
        }
    }
    fn defines(self) -> bool {
        matches!(self, Self::Id(_))
    }
}
#[derive(Copy, Clone, Default)]
struct Span {
    lo: usize,
    hi: usize,
}
#[derive(Copy, Clone)]
struct Reference {
    at: Span,
    role: Role,
    id: u32,
}
#[derive(Copy, Clone, PartialEq, Eq, Default)]
enum Kind {
    #[default]
    Other,
    Axiom,
    Theorem,
    Definition,
    Inductive,
    Metadata,
}
#[derive(Default)]
struct Row {
    sort: usize,
    kind: Kind,
    id: u32,
    refs: Vec<Reference>,
    part: Span,
    components: [Span; 3],
}

struct Reader<'a> {
    raw: &'a [u8],
    pos: usize,
}
impl<'a> Reader<'a> {
    fn peek(&self) -> Option<u8> {
        self.raw.get(self.pos).copied()
    }
    fn consume(&mut self, token: &[u8]) -> bool {
        if self.raw[self.pos..].starts_with(token) {
            self.pos += token.len();
            true
        } else {
            false
        }
    }
    fn expect(&mut self, token: &[u8]) -> Result<()> {
        if !self.consume(token) {
            return Err("unexpected JSON token".into());
        }
        Ok(())
    }
    fn number(&mut self) -> Result<Span> {
        let lo = self.pos;
        while matches!(self.peek(), Some(b'0'..=b'9')) {
            self.pos += 1;
        }
        if self.pos == lo || (self.pos > lo + 1 && self.raw[lo] == b'0') {
            return Err("invalid natural number".into());
        }
        Ok(Span { lo, hi: self.pos })
    }
    fn boolean(&mut self) -> Result<()> {
        if !self.consume(b"true") {
            self.expect(b"false")?;
        }
        Ok(())
    }
    fn unicode_digits(&mut self) -> Result<u32> {
        let mut v = 0;
        for _ in 0..4 {
            let x = self
                .peek()
                .and_then(|b| char::from(b).to_digit(16))
                .ok_or("bad Unicode escape")?;
            self.pos += 1;
            v = v * 16 + x;
        }
        Ok(v)
    }
    fn quoted(&mut self) -> Result<Span> {
        self.expect(b"\"")?;
        let lo = self.pos;
        loop {
            let b = self.peek().ok_or("unterminated string")?;
            self.pos += 1;
            match b {
                b'"' => {
                    return Ok(Span {
                        lo,
                        hi: self.pos - 1,
                    })
                }
                0..=31 => return Err("control in string".into()),
                b'\\' => {
                    let escape = self.peek().ok_or("short escape")?;
                    self.pos += 1;
                    if escape == b'u' {
                        match self.unicode_digits()? {
                            0xd800..=0xdbff => {
                                self.expect(b"\\u")?;
                                if !(0xdc00..=0xdfff).contains(&self.unicode_digits()?) {
                                    return Err("missing low surrogate".into());
                                }
                            }
                            0xdc00..=0xdfff => return Err("lone low surrogate".into()),
                            _ => {}
                        }
                    } else if !b"\"\\/bfnrt".contains(&escape) {
                        return Err("bad escape".into());
                    }
                }
                _ => {}
            }
        }
    }
    fn key(&mut self) -> Result<&'a [u8]> {
        let span = self.quoted()?;
        self.expect(b":")?;
        Ok(&self.raw[span.lo..span.hi])
    }
    fn value(&mut self, depth: u8) -> Result<()> {
        if depth > 64 {
            return Err("metadata nesting limit".into());
        }
        match self.peek() {
            Some(b'"') => {
                self.quoted()?;
            }
            Some(b't' | b'f') => self.boolean()?,
            Some(b'n') => self.expect(b"null")?,
            Some(b'[' | b'{') => {
                let object = self.peek() == Some(b'{');
                self.pos += 1;
                let end = if object { b"}" } else { b"]" };
                if self.consume(end) {
                    return Ok(());
                }
                loop {
                    if object {
                        self.key()?;
                    }
                    self.value(depth + 1)?;
                    if !self.consume(b",") {
                        break;
                    }
                }
                self.expect(end)?;
            }
            _ => {
                self.consume(b"-");
                self.number()?;
            }
        }
        Ok(())
    }
    fn header(&mut self) -> Result<()> {
        let mut seen = 0;
        self.expect(b"{")?;
        loop {
            let flag = match self.key()? {
                b"format" => {
                    self.expect(br#"{"version":"3.1.0"}"#)?;
                    1
                }
                b"exporter" => {
                    self.value(0)?;
                    2
                }
                b"lean" => {
                    self.value(0)?;
                    4
                }
                _ => return Err("unexpected metadata field".into()),
            };
            if seen & flag != 0 {
                return Err("duplicate header field".into());
            }
            seen |= flag;
            if !self.consume(b",") {
                break;
            }
        }
        if seen & 1 == 0 {
            return Err("missing format version".into());
        }
        self.expect(b"}")
    }
    fn reference(&mut self, r: &mut Row, role: Role) -> Result<()> {
        if r.refs.len() >= 1_048_576 {
            return Err("too many references in one record".into());
        }
        let at = self.number()?;
        let id = str::from_utf8(&self.raw[at.lo..at.hi])?.parse::<u32>()?;
        if role.defines() || (role == Role::Member && r.id == 0) {
            r.id = id;
        }
        if r.refs.len() == r.refs.capacity() {
            r.refs.try_reserve(16)?;
        }
        r.refs.push(Reference { at, role, id });
        Ok(())
    }
    fn refs(&mut self, r: &mut Row, role: Role) -> Result<()> {
        self.expect(b"[")?;
        if self.consume(b"]") {
            return Ok(());
        }
        loop {
            self.reference(r, role)?;
            if !self.consume(b",") {
                break;
            }
        }
        self.expect(b"]")
    }
    fn binder(&mut self, r: &mut Row) -> Result<()> {
        self.expect(br#"{"binderInfo":"#)?;
        self.quoted()?;
        self.expect(br#","body":"#)?;
        self.reference(r, Role::Expr)?;
        self.expect(br#","name":"#)?;
        self.reference(r, Role::Name)?;
        self.expect(br#","type":"#)?;
        self.reference(r, Role::Expr)?;
        self.expect(b"}")
    }

    fn object_list(&mut self, r: &mut Row, rule: bool) -> Result<()> {
        self.expect(b"[")?;
        if self.consume(b"]") {
            return Ok(());
        }
        loop {
            self.declaration(r, rule)?;
            if !self.consume(b",") {
                break;
            }
        }
        self.expect(b"]")
    }

    fn declaration(&mut self, r: &mut Row, rule: bool) -> Result<()> {
        self.expect(b"{")?;
        let mut keys: [&[u8]; 32] = [b""; 32];
        let mut flags = 0u32;
        let mut n = 0usize;
        loop {
            let k = self.key()?;
            if n == keys.len() || keys[..n].contains(&k) {
                return Err("duplicate or excess declaration field".into());
            }
            keys[n] = k;
            n += 1;
            if r.kind == Kind::Theorem
                && !matches!(k, b"all" | b"levelParams" | b"name" | b"type" | b"value")
            {
                return Err("unexpected theorem field".into());
            }
            let flag = match k {
                b"name" => {
                    self.reference(r, Role::Member)?;
                    1
                }
                b"levelParams" => {
                    self.refs(r, Role::Parameter)?;
                    2
                }
                b"type" => {
                    self.reference(r, Role::Type)?;
                    4
                }
                b"value" => {
                    self.reference(r, Role::Value)?;
                    8
                }
                b"all" | b"ctors" => {
                    self.refs(r, Role::Owner)?;
                    0
                }
                b"rules" if !rule => {
                    self.object_list(r, true)?;
                    0
                }
                b"ctor" | b"induct" => {
                    self.reference(r, Role::Owner)?;
                    16
                }
                b"rhs" => {
                    self.reference(r, Role::Expr)?;
                    32
                }
                b"cidx" | b"nfields" | b"numFields" | b"numParams" | b"numIndices"
                | b"numNested" | b"numMinors" | b"numMotives" => {
                    self.number()?;
                    0
                }
                b"isUnsafe" | b"isRec" | b"isReflexive" | b"k" => {
                    self.boolean()?;
                    0
                }
                b"safety" | b"kind" => {
                    self.quoted()?;
                    0
                }
                b"hints" => {
                    self.value(0)?;
                    0
                }
                _ => return Err("unknown declaration field".into()),
            };
            if flags & flag != 0 {
                return Err("duplicate declaration role".into());
            }
            flags |= flag;
            if !self.consume(b",") {
                break;
            }
        }
        let has_value = matches!(r.kind, Kind::Theorem | Kind::Definition);
        if (rule && flags != 48) || (!rule && (flags & 7 != 7 || has_value != (flags & 8 != 0))) {
            return Err("missing or unexpected declaration field".into());
        }
        self.expect(b"}")
    }

    fn inductive(&mut self, r: &mut Row) -> Result<()> {
        self.expect(b"{")?;
        let mut mask = 0;
        for i in 0..3 {
            if i > 0 {
                self.expect(b",")?;
            }
            let n = match self.key()? {
                b"types" => 0,
                b"ctors" => 1,
                b"recs" => 2,
                _ => return Err("unknown inductive component".into()),
            };
            if mask & (1 << n) != 0 {
                return Err("repeated component".into());
            }
            mask |= 1 << n;
            let lo = self.pos;
            self.object_list(r, false)?;
            r.components[n] = Span { lo, hi: self.pos };
        }
        if r.id == 0 {
            return Err("empty inductive declaration".into());
        }
        self.expect(b"}")
    }

    fn by_id(&mut self, r: &mut Row) -> Result<()> {
        self.reference(r, Role::Id(r.sort))?;
        self.expect(b",")?;
        match (r.sort, self.key()?) {
            (NAME, b"str") => {
                self.expect(br#"{"pre":"#)?;
                self.reference(r, Role::Name)?;
                self.expect(br#","str":"#)?;
                r.part = self.quoted()?;
                self.expect(b"}")?;
            }
            (NAME, b"num") => {
                self.expect(br#"{"i":"#)?;
                r.part = self.number()?;
                self.expect(br#","pre":"#)?;
                self.reference(r, Role::Name)?;
                self.expect(b"}")?;
            }
            (LEVEL, b"param") => self.reference(r, Role::Name)?,
            (LEVEL, b"succ") => self.reference(r, Role::Level)?,
            (LEVEL, b"max" | b"imax") => {
                self.refs(r, Role::Level)?;
                if r.refs.len() != 3 {
                    return Err("expected two levels".into());
                }
            }
            (EXPR, b"lam") => self.binder(r)?,
            (EXPR, b"sort") => self.reference(r, Role::Level)?,
            (EXPR, b"letE") => {
                self.expect(br#"{"body":"#)?;
                self.reference(r, Role::Expr)?;
                self.expect(br#","name":"#)?;
                self.reference(r, Role::Name)?;
                self.expect(br#","nondep":"#)?;
                self.boolean()?;
                self.expect(br#","type":"#)?;
                self.reference(r, Role::Expr)?;
                self.expect(br#","value":"#)?;
                self.reference(r, Role::Expr)?;
                self.expect(b"}")?;
            }
            (EXPR, b"proj") => {
                self.expect(br#"{"idx":"#)?;
                self.number()?;
                self.expect(br#","struct":"#)?;
                self.reference(r, Role::Expr)?;
                self.expect(br#","typeName":"#)?;
                self.reference(r, Role::Owner)?;
                self.expect(b"}")?;
            }
            (EXPR, b"natVal" | b"strVal") => {
                self.quoted()?;
            }
            (EXPR, b"mdata") => {
                r.kind = Kind::Metadata;
                self.expect(br#"{"data":"#)?;
                let lo = self.pos;
                self.value(0)?;
                r.part = Span { lo, hi: self.pos };
                self.expect(br#","expr":"#)?;
                self.reference(r, Role::Expr)?;
                self.expect(b"}")?;
            }
            _ => return Err("unknown table constructor".into()),
        }
        Ok(())
    }

    fn parse(&mut self, r: &mut Row) -> Result<()> {
        r.refs.clear();
        r.kind = Kind::Other;
        r.id = 0;
        self.expect(b"{")?;
        let key = self.key()?;
        match key {
            b"in" | b"il" | b"ie" => {
                r.sort = match key {
                    b"in" => NAME,
                    b"il" => LEVEL,
                    _ => EXPR,
                };
                self.by_id(r)?;
            }
            b"meta" => {
                r.sort = HEADER;
                self.header()?;
            }
            b"axiom" | b"def" | b"opaque" | b"thm" | b"quot" | b"inductive" => {
                r.sort = DECL;
                r.kind = match key {
                    b"axiom" => Kind::Axiom,
                    b"def" | b"opaque" => Kind::Definition,
                    b"thm" => Kind::Theorem,
                    b"inductive" => Kind::Inductive,
                    _ => Kind::Other,
                };
                if r.kind == Kind::Inductive {
                    self.inductive(r)?;
                } else {
                    self.declaration(r, false)?;
                }
            }
            _ => {
                r.sort = EXPR;
                match key {
                    b"app" => {
                        self.expect(br#"{"arg":"#)?;
                        self.reference(r, Role::Expr)?;
                        self.expect(br#","fn":"#)?;
                        self.reference(r, Role::Expr)?;
                        self.expect(b"}")?;
                    }
                    b"const" => {
                        self.expect(br#"{"name":"#)?;
                        self.reference(r, Role::Owner)?;
                        self.expect(br#","us":"#)?;
                        self.refs(r, Role::Level)?;
                        self.expect(b"}")?;
                    }
                    b"forallE" => self.binder(r)?,
                    b"bvar" => {
                        self.number()?;
                    }
                    b"mdata" => {
                        r.kind = Kind::Metadata;
                        self.expect(br#"{"expr":"#)?;
                        self.reference(r, Role::Expr)?;
                        self.expect(br#","data":"#)?;
                        let lo = self.pos;
                        self.value(0)?;
                        r.part = Span { lo, hi: self.pos };
                        self.expect(b"}")?;
                    }
                    _ => return Err("unknown wire record".into()),
                }
                self.expect(br#","ie":"#)?;
                self.reference(r, Role::Id(EXPR))?;
            }
        }
        self.expect(b"}")?;
        if self.pos != self.raw.len() {
            return Err("trailing data".into());
        }
        Ok(())
    }
}

struct Counts {
    used: [u32; 4],
    line: u32,
    edges: u64,
    digest: Digest,
}
impl Counts {
    fn check(&mut self, r: &Row) -> Result<()> {
        if (self.line == 1) != (r.sort == HEADER) {
            return Err("expected one initial header".into());
        }
        if r.sort == HEADER {
            return Ok(());
        }
        let seen = u64::from(self.used[r.sort]);
        if r.sort == DECL {
            if r.id == 0 {
                return Err("empty declaration".into());
            }
        } else if core_step::export_cone_step_kernel(
            START + seen,
            1,
            0,
            u64::from(r.id),
            seen,
            seen + 1,
            0,
        ) != START + seen + 1
        {
            return Err("non-dense ID".into());
        }
        for x in &r.refs {
            if x.role.defines() {
                continue;
            }
            checked(core_step::earlier(true, x.id, self.used[x.role.table()]))?;
            if matches!(x.role, Role::Owner | Role::Member) && x.id == 0 {
                return Err("anonymous binding".into());
            }
            self.edges += 1;
        }
        self.used[r.sort] += 1;
        Ok(())
    }
}

// One bounded line buffer. A failed parse, short read or missing LF
// invalidates the run even after a prefix was written successfully.
fn walk(
    input: impl Read,
    mut visit: impl FnMut(&Row, &[u8], &Counts) -> Result<()>,
) -> Result<Counts> {
    let mut source = BufReader::with_capacity(262144, input);
    let mut c = Counts {
        used: ORIGIN,
        line: 0,
        edges: 0,
        digest: Digest::new(),
    };
    let mut row = Row::default();
    let mut buf = Vec::new();
    loop {
        buf.clear();
        if source
            .by_ref()
            .take(MAX_LINE as u64)
            .read_until(b'\n', &mut buf)?
            == 0
        {
            break;
        }
        if buf.last() != Some(&b'\n') {
            return Err("missing LF or line too long".into());
        }
        if c.line >= u32::MAX - 1 {
            return Err("source too large".into());
        }
        c.digest.update(&buf)?;
        buf.pop();
        c.line += 1;
        let result = (|| -> Result<()> {
            str::from_utf8(&buf)?;
            Reader { raw: &buf, pos: 0 }.parse(&mut row)?;
            c.check(&row)?;
            visit(&row, &buf, &c)
        })();
        if let Err(e) = result {
            return Err(format!("line {}: {e}", c.line).into());
        }
    }
    if c.used[DECL] == 0 {
        return Err("empty declaration table".into());
    }
    Ok(c)
}

// NDP2 lanes use an exact component trie. A decimal component of a numeric
// name follows the same spelling convention as the indexed implementation.
fn decimal(s: &str) -> Result<u32> {
    if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) {
        return Err("expected decimal".into());
    }
    Ok(s.parse()?)
}

fn lanes(text: &str) -> Result<u64> {
    let mut result = 0;
    for part in text.split(',') {
        let n = decimal(part)?;
        if n >= 64 || result & (1u64 << n) != 0 {
            return Err("unknown or repeated lane".into());
        }
        result |= 1u64 << n;
    }
    Ok(result)
}

#[derive(Default)]
struct Target {
    components: BTreeMap<Vec<u8>, u32>,
    mask: u64,
    resolved: bool,
}

struct Requests {
    tokens: Vec<Target>,
    ranges: Vec<(u32, u32, u64)>,
    cut: [u32; 64],
    keep: [u32; 64],
    active: u64,
    residual: u64,
    covered: u64,
}

impl Requests {
    fn insert(&mut self, text: &str, mask: u64) -> Result<()> {
        let mut cur = 0;
        for (depth, part) in text.split('.').enumerate() {
            if part.is_empty() || depth >= 256 {
                return Err("invalid name depth".into());
            }
            let s = part.as_bytes();
            if let Some(&v) = self.tokens[cur].components.get(s) {
                cur = v as usize;
            } else {
                let v = self.tokens.len();
                if v >= 2_097_152 {
                    return Err("too many target components".into());
                }
                self.tokens[cur].components.insert(s.to_vec(), v as u32);
                self.tokens.try_reserve(1)?;
                self.tokens.push(Target::default());
                cur = v;
            }
        }
        self.tokens[cur].mask |= mask;
        Ok(())
    }

    fn line(&mut self, text: &str) -> Result<()> {
        if text.is_empty() || text.starts_with('#') {
            return Ok(());
        }
        let mut fields = text.splitn(3, ' ');
        let i = decimal(fields.next().ok_or("missing lane")?)? as usize;
        let window = fields.next().ok_or("missing cut")?;
        let root = fields.next().ok_or("missing selector")?;
        let (keep, cut) = if let Some((a, b)) = window.split_once(':') {
            (decimal(a)?, decimal(b)?)
        } else {
            (0, decimal(window)?)
        };
        if i >= 64 || keep > cut || cut == u32::MAX {
            return Err("invalid cut or lane".into());
        }
        let bit = 1u64 << i;
        if self.residual == bit
            || (self.active & bit != 0
                && (self.cut[i] != cut || self.keep[i] != keep || root.starts_with('~')))
        {
            return Err("mixed selectors or cuts".into());
        }
        self.active |= bit;
        self.cut[i] = cut;
        self.keep[i] = keep;
        if let Some(s) = root.strip_prefix('~') {
            if cut != 0 || self.residual != 0 {
                return Err("only one uncut residual lane".into());
            }
            self.covered = lanes(s)?;
            self.residual = bit;
        } else if let Some(s) = root.strip_prefix('@') {
            let (a, b) = s.split_once('-').ok_or("expected @FIRST-LAST")?;
            let start = decimal(a)?;
            let end = decimal(b)?;
            if start == 0 || end < start || end == u32::MAX || self.ranges.len() >= 65536 {
                return Err("invalid declaration range".into());
            }
            self.ranges.push((start, end, bit));
        } else {
            self.insert(root, bit)?;
        }
        Ok(())
    }

    fn read(arg: &str, single: bool) -> Result<Self> {
        let mut q = Self {
            tokens: vec![Target::default()],
            ranges: Vec::new(),
            cut: [0; 64],
            keep: [0; 64],
            active: 0,
            residual: 0,
            covered: 0,
        };
        if single {
            if arg.len() > 8186 {
                return Err("name too long".into());
            }
            q.active = 1;
            q.insert(arg, 1)?;
            return Ok(q);
        }
        let mut input = BufReader::new(File::open(arg)?);
        let mut buf = Vec::new();
        loop {
            buf.clear();
            if input.by_ref().take(8191).read_until(b'\n', &mut buf)? == 0 {
                break;
            }
            if buf.pop() != Some(b'\n') || buf.contains(&0) || buf.contains(&b'\r') {
                return Err("expected an LF-terminated request".into());
            }
            q.line(str::from_utf8(&buf)?)?;
        }
        if q.active == 0 || q.covered & (!q.active | q.residual) != 0 {
            return Err("invalid request coverage".into());
        }
        for i in 0..64 {
            if q.covered & (1u64 << i) != 0 && q.cut[i] != 0 {
                return Err("cut in residual base".into());
            }
        }
        Ok(q)
    }

    fn retained(&self, line: u32, mut mask: u64) -> u64 {
        for (i, (&lo, &hi)) in self.keep.iter().zip(&self.cut).enumerate() {
            if line > lo && line <= hi {
                mask &= !(1u64 << i);
            }
        }
        mask
    }
}

// Storage grows by whole pages. Integers are encoded low group first and
// consumed backward. No byte of a declaration's proof text is spooled.
const PAGE: usize = 1 << 20;
#[derive(Default)]
struct Tape {
    pages: Vec<Vec<u8>>,
    len: usize,
}
impl Tape {
    fn push(&mut self, b: u8) -> Result<()> {
        if self.len.is_multiple_of(PAGE) {
            let mut page = Vec::new();
            page.try_reserve_exact(PAGE)?;
            self.pages.try_reserve(1)?;
            self.pages.push(page);
        }
        self.pages.last_mut().ok_or("missing tape page")?.push(b);
        self.len = self.len.checked_add(1).ok_or("tape too large")?;
        Ok(())
    }
    fn put(&mut self, mut v: u64) -> Result<()> {
        self.push((v & 127) as u8)?;
        while v >= 128 {
            v >>= 7;
            self.push(128 | (v & 127) as u8)?;
        }
        Ok(())
    }
    fn byte(&self, at: &mut usize) -> Result<u8> {
        *at = at.checked_sub(1).ok_or("truncated tape")?;
        Ok(self.pages[*at / PAGE][*at % PAGE])
    }
    fn code(&self, at: &mut usize) -> Result<u64> {
        let mut v = 0;
        for _ in 0..5 {
            let b = self.byte(at)?;
            v = (v << 7) | u64::from(b & 127);
            if b < 128 {
                return Ok(v);
            }
        }
        Err("oversized tape field".into())
    }
    fn append(&mut self, r: &Row, earlier: u32) -> Result<()> {
        let mut count = 0u64;
        for x in &r.refs {
            let base = u64::from(x.id) * 8;
            let code = match x.role {
                Role::Id(_) => continue,
                Role::Owner => base + 5,
                Role::Value if r.kind == Kind::Theorem => base + 7,
                Role::Expr | Role::Type | Role::Value => u64::from(earlier - 1 - x.id) * 2,
                Role::Level => base + 3,
                _ => base + 1,
            };
            self.put(code)?;
            count += 1;
        }
        if count >= 63 {
            self.put(count)?;
        }
        self.push((count.min(63) as u8) * 4 + r.sort as u8)
    }
}

struct Binding {
    token: u32,
    owner: u32,
}
struct Graph {
    q: Requests,
    tape: Tape,
    names: Vec<Binding>,
    seeds: Vec<(u32, u64)>,
    masks: [Vec<u64>; 4],
    targets: u64,
    residual: u64,
    passes: u64,
}
impl Graph {
    fn collect(&mut self, r: &Row, line: &[u8], c: &Counts) -> Result<()> {
        match r.sort {
            HEADER => return Ok(()),
            NAME => {
                let parent = r.refs.get(1).ok_or("missing name parent")?.id;
                let prefix = self.names[parent as usize].token;
                let piece = &line[r.part.lo..r.part.hi];
                let token = self
                    .q
                    .tokens
                    .get(prefix as usize)
                    .and_then(|t| t.components.get(piece))
                    .copied()
                    .unwrap_or(u32::MAX);
                self.names.try_reserve(1)?;
                self.names.push(Binding {
                    token,
                    owner: u32::MAX,
                });
            }
            DECL => {
                let mut seed = 0;
                for x in &r.refs {
                    if x.role != Role::Member {
                        continue;
                    }
                    let b = &mut self.names[x.id as usize];
                    if b.owner != u32::MAX {
                        return Err("duplicate declaration".into());
                    }
                    b.owner = c.used[DECL] - 1;
                    if let Some(t) = self.q.tokens.get_mut(b.token as usize) {
                        if t.mask != 0 {
                            if t.resolved {
                                return Err("ambiguous target".into());
                            }
                            t.resolved = true;
                            self.targets += 1;
                            seed |= t.mask;
                        }
                    }
                }
                self.seeds.try_reserve(1)?;
                self.seeds.push((c.line, seed));
            }
            _ => {}
        }
        self.tape
            .append(r, c.used[EXPR] - u32::from(r.sort == EXPR))
    }

    fn seed(&mut self, c: &Counts) -> Result<()> {
        if self.q.cut.iter().any(|&v| v > c.line) {
            return Err("cut past source".into());
        }
        if self.q.tokens.iter().any(|v| v.mask != 0 && !v.resolved) {
            return Err("unresolved target".into());
        }
        for (v, n) in self.masks.iter_mut().zip(c.used) {
            *v = zeros(n as usize)?;
        }
        for &(start, end, mask) in &self.q.ranges {
            if end > c.line {
                return Err("range past source".into());
            }
            let first = self.seeds.partition_point(|(n, _)| *n < start);
            let last = self.seeds.partition_point(|(n, _)| *n <= end);
            if first == last {
                return Err("empty declaration range".into());
            }
            for (_, s) in &mut self.seeds[first..last] {
                *s |= mask;
            }
        }
        let mut found = 0;
        for (m, (_, s)) in self.masks[DECL]
            .iter_mut()
            .zip(std::mem::take(&mut self.seeds))
        {
            *m = s;
            found |= s;
        }
        if found != self.q.active & !self.q.residual {
            return Err("unseeded lane".into());
        }
        Ok(())
    }

    // One descending traversal suffices for wire references. A later owner
    // can acquire new lane bits, so repeat exactly while such work remains.
    fn spread(&mut self, c: &Counts) -> Result<()> {
        loop {
            let mut before = c.used;
            let mut at = self.tape.len;
            let mut changed = false;
            for line in (2..=c.line).rev() {
                let byte = self.tape.byte(&mut at)?;
                let k = (byte & 3) as usize;
                if before[k] <= ORIGIN[k] {
                    return Err("inconsistent tape counts".into());
                }
                before[k] -= 1;
                let m = self.masks[k][before[k] as usize];
                let mut n = u64::from(byte >> 2);
                if n == 63 {
                    n = self.tape.code(&mut at)?;
                }
                for _ in 0..n {
                    let v = self.tape.code(&mut at)?;
                    if m == 0 {
                        continue;
                    }
                    if v & 1 == 0 {
                        let gap = u32::try_from(v >> 1)?;
                        if gap >= before[EXPR] {
                            return Err("bad expression offset".into());
                        }
                        checked(core_step::inherit(
                            &mut self.masks[EXPR],
                            before[EXPR] - 1 - gap,
                            m,
                        ))?;
                        continue;
                    }
                    let id = (v >> 3) as u32;
                    let table = match v & 7 {
                        7 => EXPR,
                        3 => LEVEL,
                        _ => NAME,
                    };
                    if id >= before[table] {
                        return Err("forward tape reference".into());
                    }
                    let bits = if table == EXPR {
                        if k != DECL {
                            return Err("unexpected proof reference".into());
                        }
                        self.q.retained(line, m)
                    } else {
                        m
                    };
                    checked(core_step::inherit(&mut self.masks[table], id, bits))?;
                    if v & 7 == 5 {
                        let owner = self.names[id as usize].owner;
                        if owner == u32::MAX {
                            return Err("missing owner".into());
                        }
                        let fresh = checked(core_step::inherit(&mut self.masks[DECL], owner, m))?;
                        changed |= fresh && owner >= before[DECL];
                    }
                }
            }
            if at != 0 || before != ORIGIN {
                return Err("unconsumed tape".into());
            }
            self.passes += 1;
            if !changed {
                return Ok(());
            }
        }
    }

    fn resolve(&mut self, c: &Counts) -> Result<()> {
        self.seed(c)?;
        self.spread(c)?;
        if self.q.residual != 0 {
            for (marks, origin) in self.masks.iter_mut().zip(ORIGIN) {
                for m in marks.iter_mut().skip(origin as usize) {
                    if *m & self.q.covered == 0 {
                        *m |= self.q.residual;
                        self.residual += 1;
                    }
                }
            }
            if self.residual > 0 {
                self.spread(c)?;
            }
        }
        Ok(())
    }
}

// NDP2 uses little-endian lengths, one 64-bit lane word per run, and
// a trailer binding the body to the uncompressed input digest.
fn put(out: &mut impl Write, h: &mut Digest, data: &[u8]) -> Result<()> {
    out.write_all(data)?;
    h.update(data)
}
fn get<const N: usize>(r: &mut impl Read, h: &mut Digest) -> Result<[u8; N]> {
    let mut buf = [0; N];
    r.read_exact(&mut buf)?;
    h.update(&buf)?;
    Ok(buf)
}

fn plan(q: Requests, input: impl Read, mut out: impl Write) -> Result<()> {
    let mut g = Graph {
        q,
        tape: Tape::default(),
        seeds: Vec::new(),
        names: vec![Binding {
            owner: u32::MAX,
            token: 0,
        }],
        masks: Default::default(),
        targets: 0,
        residual: 0,
        passes: 0,
    };
    let c = walk(input, |r, line, c| g.collect(r, line, c))?;
    g.resolve(&c)?;
    let raw = c.digest.hex();
    let mut h = Digest::new();
    out.write_all(b"NDP2")?;
    put(&mut out, &mut h, raw.as_bytes())?;
    put(&mut out, &mut h, &g.q.active.to_le_bytes())?;
    for n in g.q.cut.iter().chain(&g.q.keep).chain(&c.used) {
        put(&mut out, &mut h, &n.to_le_bytes())?;
    }
    for (m, start) in g.masks.iter().zip(ORIGIN) {
        let mut i = start as usize;
        while i < m.len() {
            let v = m[i];
            let j = i;
            i += 1;
            while i < m.len() && m[i] == v {
                i += 1;
            }
            put(&mut out, &mut h, &u32::try_from(i - j)?.to_le_bytes())?;
            put(&mut out, &mut h, &v.to_le_bytes())?;
        }
    }
    let body = h.hex();
    out.write_all(body.as_bytes())?;
    out.flush()?;
    writeln!(
        io::stderr(),
        concat!(
            "{{\"mode\":\"plan\",\"source_sha256\":\"{}\",\"plan_body_sha256\":\"{}\",",
            "\"active\":\"{:016x}\",\"bytes\":{},\"lines\":{},\"raw_edges\":{},",
            "\"names\":{},\"levels\":{},\"exprs\":{},\"decls\":{},\"targets\":{},",
            "\"residual\":{},\"passes\":{},\"tape_bytes\":{}}}"
        ),
        raw,
        body,
        g.q.active,
        c.digest.bytes,
        c.line,
        c.edges,
        c.used[NAME] - 1,
        c.used[LEVEL] - 1,
        c.used[EXPR],
        c.used[DECL],
        g.targets,
        g.residual,
        g.passes,
        g.tape.len
    )?;
    Ok(())
}

#[derive(Default)]
struct Index {
    bits: Vec<u64>,
    bases: Vec<u32>,
    size: u32,
    total: u32,
}
impl Index {
    fn new(size: u32) -> Result<Self> {
        let n = size.div_ceil(64) as usize;
        Ok(Self {
            bits: zeros(n)?,
            bases: zeros(n)?,
            size,
            total: 0,
        })
    }
    fn set(&mut self, mut lo: u32, hi: u32) -> Result<()> {
        if hi > self.size || lo > hi {
            return Err("invalid bitmap range".into());
        }
        while lo < hi {
            let shift = lo & 63;
            let take = (hi - lo).min(64 - shift);
            self.bits[(lo >> 6) as usize] |= (u64::MAX >> (64 - take)) << shift;
            lo += take;
        }
        Ok(())
    }
    fn lookup(&self, id: u32) -> Result<(u32, bool)> {
        checked(core_step::lookup(&self.bits, &self.bases, self.size, id))
    }
    fn address(&self, id: u32) -> Result<u32> {
        checked(core_step::address(&self.bits, &self.bases, self.size, id))
    }
}

struct Selection {
    index: [Index; 4],
    source: String,
    body: String,
    mask: u64,
    keep: u32,
    cut: u32,
    raw_rows: u64,
    rows: u64,
}

impl Selection {
    fn read(mut file: impl Read, mask: u64) -> Result<Self> {
        let mut h = Digest::new();
        let mut magic = [0; 4];
        file.read_exact(&mut magic)?;
        if &magic != b"NDP2" {
            return Err("unsupported plan version".into());
        }
        let source = String::from_utf8(get::<64>(&mut file, &mut h)?.to_vec())?;
        if !source
            .bytes()
            .all(|b| b.is_ascii_digit() || matches!(b, b'a'..=b'f'))
        {
            return Err("invalid source hash".into());
        }
        let active = u64::from_le_bytes(get(&mut file, &mut h)?);
        if mask == 0 || mask & !active != 0 {
            return Err("unavailable lane".into());
        }
        let mut cuts = [0u32; 64];
        let mut keeps = [0u32; 64];
        let mut dim = [0u32; 4];
        for v in cuts.iter_mut().chain(&mut keeps).chain(&mut dim) {
            *v = u32::from_le_bytes(get(&mut file, &mut h)?);
        }
        if dim[NAME] == 0 || dim[LEVEL] == 0 || dim[DECL] == 0 {
            return Err("missing table".into());
        }
        let raw_rows = dim.iter().map(|&v| u64::from(v)).sum::<u64>() - 2;
        if raw_rows >= u64::from(u32::MAX - 1) {
            return Err("source too large".into());
        }
        let first = mask.trailing_zeros() as usize;
        let keep = keeps[first];
        let cut = cuts[first];
        for i in 0..64 {
            let bit = 1u64 << i;
            if keeps[i] > cuts[i]
                || u64::from(cuts[i]) > raw_rows + 1
                || (cuts[i] > 0 && active & bit == 0)
            {
                return Err("invalid cut".into());
            }
            if mask & bit != 0 && (keeps[i] != keep || cuts[i] != cut) {
                return Err("incompatible proof cuts".into());
            }
        }
        let mut index: [Index; 4] = Default::default();
        let mut rows = 0u64;
        for ((slot, size), origin) in index.iter_mut().zip(dim).zip(ORIGIN) {
            let mut r = Index::new(size)?;
            r.set(0, origin)?;
            let mut pos = origin;
            let mut old = None;
            while pos < size {
                let len = u32::from_le_bytes(get(&mut file, &mut h)?);
                let lanes = u64::from_le_bytes(get(&mut file, &mut h)?);
                if len == 0 || len > size - pos || lanes & !active != 0 || old == Some(lanes) {
                    return Err("invalid membership run".into());
                }
                if lanes & mask != 0 {
                    r.set(pos, pos + len)?;
                }
                old = Some(lanes);
                pos += len;
            }
            r.total = checked(core_step::build_index(&r.bits, &mut r.bases, size))?;
            rows += u64::from(r.total - origin);
            *slot = r;
        }
        let mut trailer = [0; 64];
        file.read_exact(&mut trailer)?;
        let body = h.hex();
        let mut extra = [0u8; 1];
        if body.as_bytes() != trailer || file.read(&mut extra)? != 0 {
            return Err("plan checksum or trailer".into());
        }
        Ok(Self {
            index,
            source,
            body,
            mask,
            keep,
            cut,
            raw_rows,
            rows,
        })
    }

    fn stub(&self, line: u32, r: &Row) -> bool {
        r.kind == Kind::Theorem && self.keep < line && line <= self.cut
    }

    fn summary(&self, mut out: impl Write) -> Result<()> {
        writeln!(
            out,
            concat!(
                "{{\"mode\":\"summary\",\"source_sha256\":\"{}\",\"plan_body_sha256\":\"{}\",",
                "\"lanes\":\"{:016x}\",\"source_rows\":{},\"rows\":{},\"names\":{},",
                "\"levels\":{},\"exprs\":{},\"decls\":{},\"source_decls\":{},",
                "\"within_budget\":{},\"keep\":{},\"cut\":{}}}"
            ),
            self.source,
            self.body,
            self.mask,
            self.raw_rows,
            self.rows,
            self.index[NAME].total - 1,
            self.index[LEVEL].total - 1,
            self.index[EXPR].total,
            self.index[DECL].total,
            self.index[DECL].size,
            u64::from(self.index[EXPR].total) < LIMIT,
            self.keep,
            self.cut
        )?;
        out.flush()?;
        Ok(())
    }

    fn rewrite(&self, r: &Row, line: &[u8], span: Span, buf: &mut Vec<u8>) -> Result<()> {
        let mut pos = span.lo;
        for x in &r.refs {
            if x.at.lo < span.lo || x.at.lo >= span.hi {
                continue;
            }
            if x.at.lo < pos || x.at.hi > span.hi {
                return Err("overlapping rewrite".into());
            }
            buf.extend_from_slice(&line[pos..x.at.lo]);
            let mapped = self.index[x.role.table()].address(x.id)?;
            put_id(buf, mapped);
            pos = x.at.hi;
        }
        buf.extend_from_slice(&line[pos..span.hi]);
        Ok(())
    }

    fn field(&self, r: &Row, role: Role) -> Result<u32> {
        let x = r
            .refs
            .iter()
            .find(|x| x.role == role)
            .ok_or("missing field")?;
        self.index[role.table()].address(x.id)
    }

    fn render(
        &self,
        r: &Row,
        line: &[u8],
        at: u32,
        canonical: bool,
        buf: &mut Vec<u8>,
    ) -> Result<()> {
        buf.clear();
        // Dense projection can only shorten an ID. The fixed extra space
        // covers the boundary and canonical key sequences.
        buf.try_reserve(line.len() + 128)?;
        if self.stub(at, r) {
            checked(core_step::earlier(
                true,
                at - self.keep - 1,
                self.cut - self.keep,
            ))?;
            buf.extend_from_slice(br#"{"axiom":{"isUnsafe":false,"levelParams":["#);
            let mut sep = false;
            for x in r.refs.iter().filter(|x| x.role == Role::Parameter) {
                if sep {
                    buf.push(b',');
                }
                put_id(buf, self.index[NAME].address(x.id)?);
                sep = true;
            }
            buf.extend_from_slice(br#"],"name":"#);
            put_id(buf, self.index[NAME].address(r.id)?);
            buf.extend_from_slice(br#","type":"#);
            put_id(buf, self.field(r, Role::Type)?);
            buf.extend_from_slice(b"}}");
        } else if canonical && r.kind == Kind::Inductive {
            buf.extend_from_slice(br#"{"inductive":{"types":"#);
            self.rewrite(r, line, r.components[0], buf)?;
            buf.extend_from_slice(br#","ctors":"#);
            self.rewrite(r, line, r.components[1], buf)?;
            buf.extend_from_slice(br#","recs":"#);
            self.rewrite(r, line, r.components[2], buf)?;
            buf.extend_from_slice(b"}}");
        } else if canonical && r.kind == Kind::Metadata {
            buf.extend_from_slice(br#"{"mdata":{"expr":"#);
            put_id(buf, self.field(r, Role::Expr)?);
            buf.extend_from_slice(br#","data":"#);
            buf.extend_from_slice(&line[r.part.lo..r.part.hi]);
            buf.extend_from_slice(br#"},"ie":"#);
            put_id(buf, self.index[EXPR].address(r.id)?);
            buf.push(b'}');
        } else {
            self.rewrite(
                r,
                line,
                Span {
                    lo: 0,
                    hi: line.len(),
                },
                buf,
            )?;
        }
        buf.push(b'\n');
        Ok(())
    }
}

fn put_id(out: &mut Vec<u8>, mut id: u32) {
    let mut digits = [0u8; 10];
    let mut n = 10;
    loop {
        n -= 1;
        digits[n] = b'0' + (id % 10) as u8;
        id /= 10;
        if id == 0 {
            break;
        }
    }
    out.extend_from_slice(&digits[n..]);
}

// The position of expression i is its ordinal plus the number of earlier
// non-expression records. Sample every 64 expressions, then binary search
// between adjacent samples. Names and levels have direct position tables.
struct Positions {
    named: [Vec<u32>; 2],
    gaps: Vec<u32>,
    sample: Vec<usize>,
    owners: Vec<u8>,
}
impl Positions {
    fn new(s: &Selection) -> Result<Self> {
        let mut gaps = Vec::new();
        gaps.try_reserve_exact((s.rows - u64::from(s.index[EXPR].total)) as usize)?;
        let mut sample = Vec::new();
        sample.try_reserve_exact(s.index[EXPR].total.div_ceil(64) as usize)?;
        Ok(Self {
            named: [
                zeros(s.index[NAME].total as usize)?,
                zeros(s.index[LEVEL].total as usize)?,
            ],
            gaps,
            sample,
            owners: zeros(s.index[NAME].size as usize)?,
        })
    }

    fn remember(&mut self, sort: usize, rank: u32, used: u32, cursor: u32) -> Result<()> {
        if sort == EXPR {
            if rank & 63 == 0 {
                self.sample.push(self.gaps.len());
            }
        } else {
            self.gaps.push(used);
            if sort < EXPR {
                *self.named[sort]
                    .get_mut(rank as usize)
                    .ok_or("bad ordinal")? = cursor;
            }
        }
        Ok(())
    }

    fn position(&self, k: usize, rank: u32) -> Result<u32> {
        if k < EXPR {
            return Ok(*self.named[k].get(rank as usize).ok_or("bad address")?);
        }
        if k != EXPR {
            return Err("unexpected declaration address".into());
        }
        let block = (rank >> 6) as usize;
        let lo = *self.sample.get(block).ok_or("missing expression block")?;
        let hi = self
            .sample
            .get(block + 1)
            .copied()
            .unwrap_or(self.gaps.len());
        let delta = self.gaps[lo..hi].partition_point(|&e| e <= rank);
        Ok(rank
            .checked_add(u32::try_from(lo + delta)?)
            .ok_or("position overflow")?)
    }

    fn bind(&mut self, x: &Reference, keep: bool) -> Result<()> {
        let b = self.owners.get_mut(x.id as usize).ok_or("name past plan")?;
        if x.role == Role::Member {
            if *b & 1 != 0 {
                return Err("repeated binding".into());
            }
            *b |= if keep { 3 } else { 1 };
        } else {
            *b |= if keep { 12 } else { 8 };
        }
        Ok(())
    }

    fn discharged(&self) -> Result<()> {
        for b in &self.owners {
            if b & 8 != 0 && b & 1 == 0 {
                return Err("owner not declared in source".into());
            }
            if b & 4 != 0 && b & 2 == 0 {
                return Err("owner omitted by plan".into());
            }
        }
        Ok(())
    }
}

struct Projection<'a> {
    sel: &'a Selection,
    pos: Positions,
    replay: Replay,
    seen: [u32; 4],
    cursor: u32,
    edges: u64,
    implicit: u64,
    owners: u64,
    thms: u64,
    axioms: u64,
    stubs: u64,
    digest: Digest,
    line: Vec<u8>,
    canonical: bool,
    emit: bool,
}

impl<'a> Projection<'a> {
    fn new(s: &'a Selection, canonical: bool, emit: bool) -> Result<Self> {
        if u64::from(s.index[EXPR].total) >= LIMIT {
            return Err("expression budget exceeded".into());
        }
        if s.index[DECL].total == 0 {
            return Err("selection contains no declarations".into());
        }
        Ok(Self {
            sel: s,
            pos: Positions::new(s)?,
            replay: checked(Replay::new(s.rows))?,
            seen: ORIGIN,
            cursor: 0,
            edges: 0,
            implicit: 0,
            owners: 0,
            thms: 0,
            axioms: 0,
            stubs: 0,
            digest: Digest::new(),
            line: Vec::new(),
            canonical,
            emit,
        })
    }

    fn link(&mut self, x: &Reference) -> Result<()> {
        let k = x.role.table();
        let (rank, mark) = self.sel.index[k].lookup(x.id)?;
        checked(core_step::earlier(mark, rank, self.seen[k]))?;
        if k < EXPR && x.id == 0 {
            self.implicit += 1;
        } else {
            let at = self.pos.position(k, rank)?;
            checked(self.replay.accept(
                u64::from(mark),
                2,
                u64::from(at),
                u64::from(self.cursor),
                u64::from(self.seen[EXPR]),
            ))?;
            self.edges += 1;
        }
        Ok(())
    }

    fn row(&mut self, r: &Row, c: &Counts) -> Result<bool> {
        let k = r.sort;
        let table = &self.sel.index[k];
        let (rank, kept) = table.lookup(c.used[k] - 1)?;
        let skip_value = self.sel.stub(c.line, r);
        for x in &r.refs {
            if matches!(x.role, Role::Owner | Role::Member) {
                self.pos.bind(x, kept)?;
                if kept && x.role == Role::Owner {
                    self.owners += 1;
                }
            }
            if kept && !x.role.defines() && !(skip_value && x.role == Role::Value) {
                self.link(x)?;
            }
        }
        let count = self.seen.iter().map(|&v| u64::from(v)).sum::<u64>();
        let ordinal = count + u64::from(rank) - u64::from(self.seen[k]) - 2;
        checked(self.replay.accept(
            u64::from(kept),
            u64::from(k == EXPR),
            ordinal,
            u64::from(self.cursor),
            u64::from(self.seen[EXPR]),
        ))?;
        if rank != self.seen[k] {
            return Err("rank and counter disagree".into());
        }
        if !kept {
            return Ok(false);
        }
        if rank >= table.total {
            return Err("extra ordinal".into());
        }
        self.pos.remember(k, rank, self.seen[EXPR], self.cursor)?;
        self.cursor += 1;
        self.seen[k] += 1;
        if self.replay.word() as u32 != self.cursor
            || self.replay.word() >> 32 != u64::from(self.seen[EXPR]) + 1
        {
            return Err("result readback mismatch".into());
        }
        Ok(true)
    }

    fn visit(&mut self, r: &Row, line: &[u8], c: &Counts, out: &mut impl Write) -> Result<()> {
        if r.sort != HEADER && !self.row(r, c)? {
            return Ok(());
        }
        if r.kind == Kind::Theorem {
            if self.sel.stub(c.line, r) {
                self.stubs += 1;
            } else {
                self.thms += 1;
            }
        } else if r.kind == Kind::Axiom {
            self.axioms += 1;
        }
        self.sel
            .render(r, line, c.line, self.canonical, &mut self.line)?;
        self.digest.update(&self.line)?;
        if self.emit {
            out.write_all(&self.line)?;
        }
        Ok(())
    }

    fn finish(self, c: &Counts, out: &mut impl Write) -> Result<()> {
        let s = self.sel;
        if s.source != c.digest.hex() {
            return Err("source digest differs from plan".into());
        }
        for (i, t) in s.index.iter().enumerate() {
            if self.seen[i] != t.total || c.used[i] != t.size {
                return Err("incomplete table".into());
            }
        }
        self.pos.discharged()?;
        let state = checked(self.replay.finish(
            u64::from(s.index[EXPR].total),
            u64::from(self.cursor),
            u64::from(self.seen[EXPR]),
        ))?;
        if state & 0xffff_ffff != s.rows || state >> 32 != u64::from(s.index[EXPR].total) + 1 {
            return Err("invalid terminal state".into());
        }
        out.flush()?;
        let report = format!(
            concat!(
                "{{\"mode\":\"{}\",\"source_sha256\":\"{}\",\"plan_body_sha256\":\"{}\",",
                "\"lanes\":\"{:016x}\",\"source_lines\":{},\"raw_edges\":{},",
                "\"lines\":{},\"bytes\":{},\"sha256\":\"{}\",\"names\":{},",
                "\"levels\":{},\"exprs\":{},\"decls\":{},\"theorems\":{},",
                "\"axioms\":{},\"stubs\":{},\"keep\":{},\"cut\":{},\"canonical\":{},",
                "\"edges\":{},\"implicit\":{},\"owner_refs\":{},",
                "\"events\":{},\"state\":\"{:016x}\"}}"
            ),
            if self.emit { "slice" } else { "audit" },
            s.source,
            s.body,
            s.mask,
            c.line,
            c.edges,
            self.cursor + 1,
            self.digest.bytes,
            self.digest.hex(),
            self.seen[NAME] - 1,
            self.seen[LEVEL] - 1,
            self.seen[EXPR],
            self.seen[DECL],
            self.thms,
            self.axioms,
            self.stubs,
            s.keep,
            s.cut,
            self.canonical,
            self.edges,
            self.implicit,
            self.owners,
            u64::from(c.line) + self.edges,
            state
        );
        if self.emit {
            writeln!(io::stderr(), "{report}")?;
        } else {
            writeln!(out, "{report}")?;
            out.flush()?;
        }
        Ok(())
    }
}

// Local fixtures use all 64 choices of vertex set as simultaneous lanes.
fn graph_checks() -> Result<u64> {
    let mut seeds = [0u64; 6];
    for selection in 0..64 {
        for (i, node) in seeds.iter_mut().enumerate() {
            if selection & (1 << i) != 0 {
                *node |= 1u64 << selection;
            }
        }
    }
    let mut closed = 0u64;
    let mut edges = Vec::with_capacity(15);
    for graph in 0u32..32768 {
        let mut bad = 0;
        let mut bits = graph;
        edges.clear();
        let mut cones = [0u64; 6];
        for i in 0..6 {
            cones[i] = 1 << i;
            for j in 0..i {
                if bits & 1 != 0 {
                    edges.push((i as u32, j as u32));
                    bad |= seeds[i] & !seeds[j];
                    cones[i] |= cones[j];
                }
                bits >>= 1;
            }
        }
        let mut result = seeds;
        checked(core_step::close_dag(&mut result, &edges))?;
        checked(core_step::validate_dag(&result, &edges))?;
        for (j, m) in result.iter().enumerate() {
            let mut reference = 0;
            for (i, cone) in cones.iter().enumerate() {
                if cone & (1u64 << j) != 0 {
                    reference |= seeds[i];
                }
            }
            if *m != reference {
                return Err("least closure mismatch".into());
            }
        }
        closed += u64::from((!bad).count_ones());
    }
    if closed != 450496 {
        return Err("closed selection count".into());
    }
    Ok(closed)
}

fn rank_checks() -> Result<()> {
    for mask in 0u64..65536 {
        let bits = [mask];
        let mut base = [0];
        let count = checked(core_step::build_index(&bits, &mut base, 16))?;
        let mut n = 0;
        for i in 0..16 {
            if checked(core_step::rank1(&bits, i))? != n {
                return Err("position mismatch".into());
            }
            let x = core_step::address(&bits, &base, 16, i);
            if mask & (1 << i) != 0 {
                if x != Ok(n) {
                    return Err("gap in dense order".into());
                }
                n += 1;
            } else if x != Err(Fault::Missing) {
                return Err("omitted address resolved".into());
            }
        }
        if n != count {
            return Err("rank count mismatch".into());
        }
    }
    let mut b = [0; 3];
    let bits = [1, u64::MAX, 1];
    if checked(core_step::build_index(&bits, &mut b, 129))? != 66
        || checked(core_step::address(&bits, &b, 129, 128))? != 65
        || checked(core_step::rank1(&bits, 129))? != 66
    {
        return Err("word boundary".into());
    }
    Ok(())
}

fn rejection_checks() -> Result<usize> {
    let tests = [
        core_step::validate_dag(&[0, 1], &[(1, 0)]),
        core_step::validate_dag(&[1, 1], &[(1, 1)]),
        core_step::validate_dag(&[1, 1], &[(0, 1)]),
        core_step::close_dag(&mut [0, 1], &[(2, 0)]),
        core_step::close_dag(&mut [1, 1], &[(0, 1), (1, 0)]),
        core_step::earlier(false, 0, 1),
        core_step::earlier(true, 3, 3),
        core_step::earlier(true, 4, 3),
        core_step::earlier(true, 0, u32::MAX),
        core_step::build_index(&[2], &mut [0], 1).map(|_| ()),
        core_step::build_index(&[0], &mut [], 1).map(|_| ()),
        core_step::rank1(&[0], 65).map(|_| ()),
        core_step::address(&[0], &[0], 1, 0).map(|_| ()),
        core_step::address(&[1], &[0], 1, 1).map(|_| ()),
        Replay::new(START).map(|_| ()),
    ];
    if tests.iter().any(|v| v.is_ok()) {
        return Err("invalid structural case accepted".into());
    }
    let events = [
        (0, 2, 0, 0, 0),
        (1, 2, 0, 0, 0),
        (1, 0, 1, 0, 0),
        (0, 1, 1, 0, 0),
        (2, 1, 0, 0, 0),
        (1, 4, 0, 0, 0),
        (1, 3, 0, 0, 0),
        (0, 3, 0, 0, 0),
        (1, 1, 0, 1, 0),
        (1, 0, 0, 0, 1),
        (1, 0, 0, 0, LIMIT),
        (1, u64::MAX, 0, 0, 0),
        (u64::MAX, 2, 0, 0, 0),
        (1, 0, u64::MAX, 0, 0),
        (1, 0, 0, u64::MAX, 0),
    ];
    for (m, k, d, s, e) in events {
        let mut r = checked(Replay::new(1))?;
        if r.accept(m, k, d, s, e).is_ok() || r.accept(1, 0, 0, 0, 0).is_ok() || r.word() != 0 {
            return Err("unlatched negative control".into());
        }
    }
    let end = LIMIT - 1;
    let word = (end + 1) * START + end;
    if core_step::export_cone_step_kernel(word, 1, 1, end, end, LIMIT, end) != 0 {
        return Err("capacity guard failed".into());
    }
    Ok(tests.len() + events.len() + 1)
}

// The corpus digest also detects missing, duplicated or reordered records.
fn parity(input: impl Read) -> Result<(u64, String)> {
    const PIN: &str = "98b9921040cafe6784121bb5f6fdc59dc9ca5ba10c54364c97060600850f157d";
    let mut lines = BufReader::new(input);
    let mut buf = Vec::new();
    let mut count = 0u64;
    let mut h = Digest::new();
    loop {
        buf.clear();
        if lines.by_ref().take(200).read_until(b'\n', &mut buf)? == 0 {
            break;
        }
        count += 1;
        h.update(&buf)?;
        if count > 155296 || buf.pop() != Some(b'\n') {
            return Err("bad vector framing".into());
        }
        let mut fields = str::from_utf8(&buf)?.split(' ');
        let mut v = [0u64; 8];
        for a in &mut v {
            *a = fields.next().ok_or("short vector")?.parse()?;
        }
        if fields.next().is_some() {
            return Err("long vector".into());
        }
        let [w, m, k, d, s, t, e, want] = v;
        if core_step::export_cone_step_kernel(w, m, k, d, s, t, e) != want {
            return Err(format!("scalar mismatch at vector {count}").into());
        }
    }
    if count != 155296 || h.hex() != PIN {
        return Err("incomplete or altered corpus".into());
    }
    Ok((count, h.hex()))
}

fn self_test(input: impl Read, local: bool, mut out: impl Write) -> Result<()> {
    let (n, digest) = if local {
        (0, String::new())
    } else {
        parity(input)?
    };
    let closed = graph_checks()?;
    rank_checks()?;
    let bad = rejection_checks()?;
    let mut h = Digest::new();
    h.update(b"a")?;
    h.update(b"bc")?;
    if h.hex() != "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" {
        return Err("digest known answer".into());
    }
    writeln!(
        out,
        concat!(
            "{{\"vectors\":{},\"vector_sha256\":\"{}\",\"negative_controls\":{},",
            "\"ordinal_subsets\":65536,\"graphs\":32768,\"closed\":{},\"ok\":true}}"
        ),
        n, digest, bad, closed
    )?;
    out.flush()?;
    Ok(())
}

fn run() -> Result<()> {
    let args: Vec<String> = env::args_os()
        .skip(1)
        .map(|s| s.into_string().map_err(|_| "non-UTF-8 argument"))
        .collect::<std::result::Result<_, _>>()?;
    let input = io::stdin().lock();
    let mut out = BufWriter::with_capacity(262144, io::stdout().lock());
    match args.as_slice() {
        [mode] if mode == "--self-test" => self_test(input, false, out),
        [mode, local] if mode == "--self-test" && local == "--local" => self_test(input, true, out),
        [mode, arg] if mode == "--plan" || mode == "--root" => {
            plan(Requests::read(arg, mode == "--root")?, input, out)
        }
        [mode, path, ids, opts @ ..]
            if matches!(mode.as_str(), "--summary" | "--slice" | "--audit") =>
        {
            let mut canonical = false;
            let mut cuts = false;
            for opt in opts {
                match opt.as_str() {
                    "--canonical" if !canonical => canonical = true,
                    "--allow-cuts" if !cuts => cuts = true,
                    _ => return Err("unknown or repeated option".into()),
                }
            }
            let s = Selection::read(BufReader::new(File::open(path)?), lanes(ids)?)?;
            if mode == "--summary" {
                if !opts.is_empty() {
                    return Err("unexpected summary options".into());
                }
                return s.summary(out);
            }
            if s.cut != 0 && !cuts {
                return Err("cut lane requires --allow-cuts".into());
            }
            let mut job = Projection::new(&s, canonical, mode == "--slice")?;
            let counts = walk(input, |r, line, c| job.visit(r, line, c, &mut out))?;
            job.finish(&counts, &mut out)
        }
        _ => Err(concat!(
            "usage: check_and_slice --self-test [--local] | --root NAME | --plan REQUESTS\n",
            "       check_and_slice --summary PLAN LANES\n",
            "       check_and_slice --slice|--audit PLAN LANES [--canonical] [--allow-cuts]"
        )
        .into()),
    }
}

fn main() -> std::process::ExitCode {
    if let Err(e) = run() {
        let _ = writeln!(io::stderr(), "slice: {e}");
        std::process::ExitCode::FAILURE
    } else {
        std::process::ExitCode::SUCCESS
    }
}
