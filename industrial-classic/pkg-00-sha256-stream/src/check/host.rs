// SPDX-License-Identifier: MIT
// Copyright (c) 2026 Natsuki Yamaguchi
#![forbid(unsafe_code)]
extern crate sha256;
use std::io::{self, Read, Write};
fn word(src: &mut &[u8]) -> usize {
    let (a,t) = src.split_at(4);
    *src=t;
    u32::from_le_bytes(a.try_into().unwrap()) as usize
}
fn main() {
    assert_eq!(std::mem::size_of::<sha256::Sha256>(),104);
    let mut buffer=Vec::new();
    io::stdin().read_to_end(&mut buffer).unwrap();
    let mut src=buffer.as_slice();
    let mut out=io::stdout().lock();
    for _ in 0..word(&mut src) {
        let n=word(&mut src);
        let count=word(&mut src);
        let (data,t)=src.split_at(n);
        src=t;
        let mut h=sha256::Sha256::new();
        let mut offset=0;
        for _ in 0..count {
            let stop=offset+word(&mut src);
            assert!(h.update(&data[offset..stop]));
            offset=stop;
        }
        assert_eq!(offset,n);
        out.write_all(&h.finalize()).unwrap();
    }
    assert!(src.is_empty());
}
