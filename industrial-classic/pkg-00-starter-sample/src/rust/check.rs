// SPDX-License-Identifier: MIT
// Copyright (c) 2026 Natsuki Yamaguchi
#![forbid(unsafe_code)]
use std::io::{self, BufRead, Write};

fn main() -> io::Result<()> {
    let mut previous = None;
    let mut output = io::BufWriter::new(io::stdout().lock());
    for line in io::stdin().lock().lines() {
        let line = line?;
        let mut words = line.split_ascii_whitespace();
        let restart = words.next().unwrap();
        let mut read = || u32::from_str_radix(words.next().unwrap(), 16).unwrap();
        let (a, b, c, d) = (read(), read(), read(), read());
        assert!(words.next().is_none());
        let current = match restart {
            "1" => a,
            "0" => previous.expect("missing previous code"),
            _ => panic!("bad fixture"),
        };
        assert_eq!(current, a);
        let code = ramp::step(current, b, c, d);
        writeln!(output, "{code:08x}")?;
        previous = Some(code);
    }
    assert!(previous.is_some());
    output.flush()
}
