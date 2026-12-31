// SPDX-License-Identifier: MIT
// Copyright (c) 2026 Natsuki Yamaguchi ("Copull")
// https://copull.ai | https://github.com/copull-ai/proofs
#![forbid(unsafe_code)]

//! Turn the two actual, optimized scalar IR functions into a QF_BV query.
//! Deliberately small grammar for the pinned compilers. Reject calls, loads,
//! stores, loops and unrecognized instructions. Each path is expanded with
//! its own SSA environment. This validates the two IR functions under their
//! pure bit-vector semantics. It is not a proof of a compiler or backend.

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fs;
use std::io::{self, Write};

type Result<T> = std::result::Result<T, String>;
const ARGS: [&str; 7] = ["w", "m", "k", "d", "s", "t", "e"];

struct Function {
    entry: String,
    args: Vec<String>,
    blocks: BTreeMap<String, Vec<String>>,
    limit: u64,
}

fn number(n: &str) -> Result<u64> {
    n.parse().map_err(|_| format!("expected u64: {n}"))
}
fn label(name: &str) -> Result<&str> {
    name.strip_prefix('%')
        .ok_or_else(|| format!("bad label {name}"))
}

fn parse(src: &str, needle: &str) -> Result<Function> {
    let names: Vec<_> = src
        .lines()
        .enumerate()
        .filter(|(_, l)| l.starts_with("define ") && l.contains(needle))
        .collect();
    if names.len() != 1 {
        return Err(format!("expected exactly one definition matching {needle}"));
    }
    let (pos, signature) = names[0];
    let (declaration, body) = signature.split_once('@').ok_or("missing symbol")?;
    let (_, parameters) = body.split_once('(').ok_or("missing parameters")?;
    let (parameters, tail) = parameters.split_once(')').ok_or("missing suffix")?;
    let group = tail
        .split_ascii_whitespace()
        .find(|x| x.starts_with('#'))
        .ok_or("no attributes")?;
    let attr = format!("attributes {group} = ");
    if !src
        .lines()
        .any(|l| l.starts_with(&attr) && l.contains("memory(none)"))
    {
        return Err("expected a memory-free function".into());
    }
    let (_, range) = declaration
        .split_once("range(i64 0, ")
        .ok_or("missing return range")?;
    let limit = number(range.strip_suffix(") i64 ").ok_or("bad return type")?)?;
    let args: Vec<_> = parameters
        .split(", ")
        .map(|p| {
            p.strip_prefix("i64 noundef ")
                .filter(|s| s.starts_with('%') && !s.contains(' '))
                .map(String::from)
                .ok_or("expected an unconstrained i64 formal")
        })
        .collect::<std::result::Result<_, _>>()?;
    if args.len() != 7 {
        return Err("seven words required".into());
    }
    let mut entry = String::new();
    let mut block = "7".to_string();
    let mut blocks: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut iter = src.lines().skip(pos + 1);
    loop {
        let line = iter
            .next()
            .ok_or("unterminated function")?
            .split(';')
            .next()
            .unwrap_or("")
            .trim();
        if line.is_empty() {
            continue;
        }
        if line == "}" {
            break;
        }
        if let Some(name) = line.strip_suffix(':') {
            if blocks.contains_key(name) {
                return Err("duplicate block".into());
            }
            block = name.into();
            continue;
        }
        if entry.is_empty() {
            entry = block.clone();
        }
        let mut instruction = line.to_string();
        if line.starts_with("switch ") {
            loop {
                let piece = iter.next().ok_or("unterminated switch")?.trim();
                instruction.push(' ');
                instruction.push_str(piece);
                if piece == "]" {
                    break;
                }
            }
        }
        blocks.entry(block.clone()).or_default().push(instruction);
    }
    if blocks.is_empty() || blocks.len() > 64 {
        return Err("unexpected control-flow graph".into());
    }
    Ok(Function {
        entry,
        args,
        blocks,
        limit,
    })
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Sort {
    Word,
    Flag,
}
impl Sort {
    fn smt(self) -> &'static str {
        if self == Self::Word {
            "(_ BitVec 64)"
        } else {
            "Bool"
        }
    }
}

fn constant(x: u64) -> String {
    format!("#x{x:016x}")
}
fn disjoin(v: &[String]) -> String {
    match v {
        [] => "false".into(),
        [one] => one.clone(),
        _ => format!("(or {})", v.join(" ")),
    }
}

#[derive(Clone, Default)]
struct Path {
    at: String,
    from: String,
    guard: String,
    visited: BTreeSet<String>,
    vars: BTreeMap<String, (Sort, String)>,
}

impl Path {
    fn read(&self, x: &str, kind: Sort) -> Result<String> {
        if !x.starts_with('%') && kind == Sort::Word {
            return Ok(constant(number(x)?));
        }
        let (s, v) = self
            .vars
            .get(x)
            .ok_or_else(|| format!("undefined SSA value {x}"))?;
        if *s != kind {
            return Err("SSA type mismatch".into());
        }
        Ok(v.clone())
    }
    fn word(&self, x: &str) -> Result<String> {
        self.read(x, Sort::Word)
    }
    fn flag(&self, x: &str) -> Result<String> {
        self.read(x, Sort::Flag)
    }
}

struct Query {
    name: String,
    sequence: usize,
    definitions: String,
    problems: Vec<String>,
    results: Vec<(String, String)>,
}

impl Query {
    fn var(&mut self, sort: Sort, term: &str) -> String {
        self.sequence += 1;
        let v = format!("{}_{}", self.name, self.sequence);
        self.definitions
            .push_str(&format!("(define-fun {v} () {} {term})\n", sort.smt()));
        v
    }

    fn require(&mut self, p: &Path, property: &str) {
        self.problems
            .push(format!("(and {} (not {property}))", p.guard));
    }

    // Sufficient arithmetic conditions checked on reachable paths, even
    // for operations that lack the IR's signed or unsigned no-wrap flags.
    fn operation(&mut self, p: &Path, text: &str) -> Result<(Sort, String)> {
        use Sort::*;
        let raw = text.replace(',', " ");
        let tokens: Vec<_> = raw.split_ascii_whitespace().collect();
        let term = match tokens.as_slice() {
            [op @ ("and" | "or"), "i1", x, y] => {
                (Flag, format!("({op} {} {})", p.flag(x)?, p.flag(y)?))
            }
            ["icmp", pred, "i64", x, y] | ["icmp", "samesign", pred, "i64", x, y] => {
                let x = p.word(x)?;
                let y = p.word(y)?;
                if tokens.len() == 6 {
                    self.require(
                        p,
                        &format!("(= ((_ extract 63 63) {x}) ((_ extract 63 63) {y}))"),
                    );
                }
                let op = match *pred {
                    "ugt" => "bvugt",
                    "ult" => "bvult",
                    "eq" => "=",
                    "ne" => "distinct",
                    _ => return Err(format!("unsupported comparison {pred}")),
                };
                (Flag, format!("({op} {x} {y})"))
            }
            ["select", "i1", c, "i64", a, "i64", b] => (
                Word,
                format!("(ite {} {} {})", p.flag(c)?, p.word(a)?, p.word(b)?),
            ),
            [op @ ("shl" | "mul" | "add"), "nuw", "nsw", "i64", x, y]
            | [op @ ("shl" | "mul" | "add"), "i64", x, y] => {
                let a = p.word(x)?;
                let b = p.word(y)?;
                let expression = format!("(bv{op} {a} {b})");
                let positive = constant(1 << 63);
                let safe = match *op {
                    "add" => {
                        let lhs = format!("(bvult {a} {positive})");
                        let rhs = format!("(bvult {b} {positive})");
                        format!("(and {lhs} {rhs} (bvult {expression} {positive}))")
                    }
                    "mul" => {
                        let low = constant(1 << 31);
                        format!("(and (bvult {a} {low}) (bvult {b} {low}))")
                    }
                    "shl" => {
                        let by = number(y)?;
                        if by >= 64 {
                            return Err("invalid shift".into());
                        }
                        format!("(bvult {a} {})", constant(1u64 << (63 - by)))
                    }
                    _ => return Err("invalid arithmetic".into()),
                };
                self.require(p, &safe);
                (Word, expression)
            }
            ["phi", "i64", arms @ ..] => {
                if arms.is_empty() || !arms.len().is_multiple_of(4) {
                    return Err("bad phi".into());
                }
                let mut val = None;
                for group in arms.as_chunks::<4>().0 {
                    if group[0] != "[" || group[3] != "]" {
                        return Err("bad phi arm".into());
                    }
                    if label(group[2])? == p.from {
                        if val.is_some() {
                            return Err("ambiguous phi".into());
                        }
                        val = Some(p.word(group[1])?);
                    }
                }
                (Word, val.ok_or("no matching predecessor")?)
            }
            _ => return Err(format!("unsupported scalar instruction: {text}")),
        };
        Ok((term.0, self.var(term.0, &term.1)))
    }

    fn advance(&mut self, work: &mut Vec<Path>, p: &Path, branch: &str, guard: &str) -> Result<()> {
        let v = self.var(Sort::Flag, &format!("(and {} {guard})", p.guard));
        let next = Path {
            at: label(branch)?.into(),
            from: p.at.clone(),
            guard: v,
            ..p.clone()
        };
        work.push(next);
        Ok(())
    }

    fn emit(f: &Function, name: &str) -> Result<String> {
        let mut q = Self {
            name: name.into(),
            sequence: 0,
            definitions: String::new(),
            problems: Vec::new(),
            results: Vec::new(),
        };
        let mut start = Path {
            at: f.entry.clone(),
            guard: "true".into(),
            ..Path::default()
        };
        for (src, smt) in f.args.iter().zip(ARGS) {
            start.vars.insert(src.clone(), (Sort::Word, smt.into()));
        }
        let mut work = vec![start];
        let mut reached = BTreeSet::new();
        while let Some(mut p) = work.pop() {
            if !p.visited.insert(p.at.clone()) {
                return Err("loop in scalar function".into());
            }
            if q.sequence > 8192 {
                return Err("path limit exceeded".into());
            }
            reached.insert(p.at.clone());
            let code = f.blocks.get(&p.at).ok_or("branch to unknown block")?;
            let (last, ops) = code.split_last().ok_or("empty block")?;
            for line in ops {
                let (id, term) = line
                    .split_once(" = ")
                    .ok_or_else(|| format!("unmodeled action: {line}"))?;
                let value = q.operation(&p, term)?;
                if p.vars.insert(id.into(), value).is_some() {
                    return Err("redefined SSA value".into());
                }
            }
            let raw = last.replace(',', " ");
            let parts: Vec<_> = raw.split_ascii_whitespace().collect();
            match parts.as_slice() {
                ["ret", "i64", x] => {
                    let value = p.word(x)?;
                    q.require(&p, &format!("(bvult {value} {})", constant(f.limit)));
                    q.results.push((p.guard, value));
                }
                ["br", "label", dest] => q.advance(&mut work, &p, dest, "true")?,
                ["br", "i1", v, "label", yes, "label", no] => {
                    let test = p.flag(v)?;
                    q.advance(&mut work, &p, yes, &test)?;
                    q.advance(&mut work, &p, no, &format!("(not {test})"))?;
                }
                ["switch", "i64", v, "label", fallback, "[", cases @ .., "]"] => {
                    if cases.is_empty() || !cases.len().is_multiple_of(4) {
                        return Err("malformed switch".into());
                    }
                    let value = p.word(v)?;
                    let mut tests = Vec::new();
                    for c in cases.as_chunks::<4>().0 {
                        if c[0] != "i64" || c[2] != "label" {
                            return Err("bad switch case".into());
                        }
                        let test = format!("(= {value} {})", constant(number(c[1])?));
                        if tests.contains(&test) {
                            return Err("duplicate case".into());
                        }
                        q.advance(&mut work, &p, c[3], &test)?;
                        tests.push(test);
                    }
                    q.advance(
                        &mut work,
                        &p,
                        fallback,
                        &format!("(not {})", disjoin(&tests)),
                    )?;
                }
                _ => return Err(format!("unsupported terminator: {last}")),
            }
        }
        if reached.len() != f.blocks.len() || q.results.is_empty() {
            return Err("unvisited code".into());
        }
        let mut result = constant(0);
        let mut paths = Vec::new();
        for (guard, x) in q.results {
            paths.push(guard.clone());
            result = format!("(ite {guard} {x} {result})");
        }
        q.problems.push(format!("(not {})", disjoin(&paths)));
        q.definitions.push_str(&format!(
            "(define-fun {name}_out () (_ BitVec 64) {result})\n"
        ));
        q.definitions.push_str(&format!(
            "(define-fun {name}_bad () Bool {})\n",
            disjoin(&q.problems)
        ));
        Ok(q.definitions)
    }
}

// Independent model: decode each half, then apply one of three additions
// to the original word. No re-encoding formula is imported from either IR.
const MODEL: &str = r#"
(define-fun zero () (_ BitVec 64) #x0000000000000000)
(define-fun one () (_ BitVec 64) #x0000000000000001)
(define-fun ready () Bool
  (and (bvult t #x0000000100000000) (bvule s t) (bvule e s)
       (bvult e #x0000000040000000) (bvule m one)
       (= s (bvand w #x00000000ffffffff))
       (= (bvadd e one) (bvlshr w #x0000000000000020))))
(define-fun row () Bool
  (and (bvule k one) (= d s)
       (or (= m zero) (and (bvult s t)
                   (or (= k zero) (bvult e #x000000003fffffff))))))
(define-fun link () Bool
  (and (= k #x0000000000000002) (= m one) (bvult d s) (bvult s t)))
(define-fun done () Bool
  (and (= k #x0000000000000003) (= m one) (= d e) (= s t)))
(define-fun model () (_ BitVec 64)
  (ite (and ready (or row link done))
    (ite (and row (= m one))
      (bvadd w (ite (= k one) #x0000000100000001 one)) w) zero))
; Each of these five existential counterexample queries must be unsatisfiable.
(push 1)(assert c_bad)(check-sat)(pop 1)
(push 1)(assert r_bad)(check-sat)(pop 1)
(push 1)(assert (distinct c_out r_out))(check-sat)(pop 1)
(push 1)(assert (distinct c_out model))(check-sat)(pop 1)
(push 1)(assert (distinct r_out model))(check-sat)(pop 1)
; A one-bit fault on an actual successful expression row must be detectable.
(push 1)
(assert (and (= w #x0000000100000000) (= m one) (= k one)
             (= d zero) (= s zero) (= t one) (= e zero)
             (= model #x0000000200000001)
             (distinct c_out (bvxor r_out one))))
(check-sat)
(pop 1)
(exit)
"#;

fn run() -> Result<()> {
    let args: Vec<_> = env::args_os().skip(1).collect();
    if args.len() != 2 {
        return Err("usage: verify_scalar_ir kernel-c.ll kernel-rust.ll".into());
    }
    let mut query = String::from("(set-logic QF_BV)\n");
    for id in ARGS {
        query.push_str(&format!("(declare-fun {id} () (_ BitVec 64))\n"));
    }
    for (file, pattern, prefix) in [
        (&args[0], "@l_ConeReplay_exportConeStepKernel(", "c"),
        (&args[1], "export_cone_step_kernel(", "r"),
    ] {
        let source = fs::read_to_string(file).map_err(|e| e.to_string())?;
        let f = parse(&source, pattern)?;
        query.push_str(&Query::emit(&f, prefix)?);
    }
    query.push_str(MODEL);
    io::stdout()
        .write_all(query.as_bytes())
        .map_err(|e| e.to_string())
}
fn main() -> Result<()> {
    run()
}
