// SPDX-License-Identifier: MIT
// Copyright (c) 2026 Natsuki Yamaguchi ("Copull")
// https://copull.ai | https://github.com/copull-ai/proofs
#![no_std]
#![forbid(unsafe_code)]

//! Compare a scalar function with an independently produced vector stream.
//! For every line, supply N inputs and one expected output as canonical
//! unsigned decimal words, separated by one space and terminated by LF.
//! Pass a Rust function on an array of 4, 6, 7 or another number of words.
//! The caller authenticates the corpus and supplies its positive row count.
//! This library needs neither a foreign interface nor an allocator.

/// The first discrepancy stops the stream. Indices start at zero.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Fault {
    Empty,
    Truncated(u64),
    Extra(u64),
    Syntax(u64),
    Mismatch {
        index: u64,
        expected: u64,
        actual: u64,
    },
}

fn decimal(bytes: &[u8]) -> Option<u64> {
    if bytes.is_empty() || bytes.len() > 20 || (bytes.len() > 1 && bytes[0] == b'0') {
        return None;
    }
    let mut value = 0u64;
    for &byte in bytes {
        if !byte.is_ascii_digit() {
            return None;
        }
        value = value.checked_mul(10)?.checked_add(u64::from(byte - b'0'))?;
    }
    Some(value)
}

fn parse<const N: usize>(line: &[u8]) -> Option<([u64; N], u64)> {
    let mut fields = line.strip_suffix(b"\n")?.split(|&c| c == b' ');
    let mut words = [0; N];
    for x in &mut words {
        *x = decimal(fields.next()?)?;
    }
    let expected = decimal(fields.next()?)?;
    if fields.next().is_some() {
        return None;
    }
    Some((words, expected))
}

#[must_use = "call finish to reject truncated input"]
pub struct Check<const N: usize> {
    target: u64,
    count: u64,
    first: Option<Fault>,
}

impl<const N: usize> Check<N> {
    pub const fn new(target: u64) -> Self {
        Self {
            target,
            count: 0,
            first: if target == 0 {
                Some(Fault::Empty)
            } else {
                None
            },
        }
    }

    /// The callback is invoked only on a complete, well-formed record.
    pub fn push(&mut self, line: &[u8], eval: impl FnOnce([u64; N]) -> u64) -> Result<(), Fault> {
        if let Some(e) = self.first {
            return Err(e);
        }
        let index = self.count;
        let err = if index == self.target {
            Fault::Extra(index)
        } else if let Some((words, expected)) = parse(line) {
            let actual = eval(words);
            if actual == expected {
                self.count += 1;
                return Ok(());
            }
            Fault::Mismatch {
                index,
                expected,
                actual,
            }
        } else {
            Fault::Syntax(index)
        };
        self.first = Some(err);
        Err(err)
    }

    /// Consume the checker, returning the checked row count on success.
    pub fn finish(self) -> Result<u64, Fault> {
        if let Some(e) = self.first {
            Err(e)
        } else if self.count != self.target {
            Err(Fault::Truncated(self.count))
        } else {
            Ok(self.count)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn exact_count_and_arity() {
        let mut a = Check::<2>::new(2);
        assert!(a.push(b"1 0 1\n", |[x, y]| x + y).is_ok());
        assert!(a
            .push(b"0 18446744073709551615 18446744073709551615\n", |[x, y]| x
                + y)
            .is_ok());
        assert_eq!(a.finish(), Ok(2));
        assert_eq!(Check::<4>::new(0).finish(), Err(Fault::Empty));
        assert_eq!(Check::<6>::new(1).finish(), Err(Fault::Truncated(0)));
        let mut b = Check::<7>::new(1);
        assert!(b.push(b"0 1 2 3 4 5 6 6\n", |x| x[6]).is_ok());
        assert_eq!(b.push(b"0\n", |_| 0), Err(Fault::Extra(1)));
        assert_eq!(b.finish(), Err(Fault::Extra(1)));
    }
    #[test]
    fn errors_are_permanent() {
        let mut c = Check::<1>::new(1);
        let err = Fault::Mismatch {
            index: 0,
            expected: 1,
            actual: 0,
        };
        assert_eq!(c.push(b"0 1\n", |[x]| x), Err(err));
        assert_eq!(c.push(b"0 0\n", |_| 1), Err(err));
        assert_eq!(c.finish(), Err(err));
        for line in [
            b"01 0\n" as &[u8],
            b"+1 1\n",
            b"1  1\n",
            b"1 1",
            b"1 1\r\n",
            b"1 1 \n",
            b"1\n",
            b"1 1 1\n",
            b"18446744073709551616 0\n",
            b"\xff 0\n",
        ] {
            let mut input = Check::<1>::new(1);
            assert_eq!(input.push(line, |_| panic!()), Err(Fault::Syntax(0)));
            assert_eq!(input.finish(), Err(Fault::Syntax(0)));
        }
    }
}
