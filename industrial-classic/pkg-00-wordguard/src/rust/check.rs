// SPDX-License-Identifier: MIT
// Copyright (c) 2026 Natsuki Yamaguchi
#![forbid(unsafe_code)]

// Host-only test driver. The wordguard library itself uses core.
use std::io::{self, BufRead};
use wordguard::{choose, equal_mask, erase_word, scan, wipe};

fn main() {
    assert_eq!(scan(17, 73, &[], &[]), Some(17));
    assert_eq!(scan(17, 73, &[], &[1]), None);
    assert_eq!(scan(17, 73, &[1], &[]), None);
    for (row, line) in io::stdin().lock().lines().enumerate() {
        let values = line.unwrap().split_whitespace()
            .map(|w| u32::from_str_radix(w, 16).unwrap()).collect::<Vec<_>>();
        let [a, b, x, y]: [u32; 4] = values.try_into().unwrap();
        let left = [a, b, x, y];
        let mut right = left;
        let k = row % 5;
        if k < 4 {
            right[k] ^= 1u32 << (row % 32);
        }
        for n in 0..=4 {
            assert_eq!(scan(x, y, &left[..n], &right[..n]), Some(if k < n { y } else { x }));
            assert_eq!(scan(x, y, &left[..n], &left[..n]), Some(x));
            let original = [0x13579bdf, a, b, x, y, 0x2468ace0];
            let mut buffer = original;
            wipe(&mut buffer[1..1+n]);
            for j in 0..6 {
                assert_eq!(buffer[j], if j > 0 && j <= n { 0 } else { original[j] });
            }
            #[cfg(target_has_atomic = "32")]
            {
                use core::sync::atomic::{AtomicU32, Ordering};
                let shared = original.map(AtomicU32::new);
                wordguard::wipe_atomic(&shared[1..1+n]);
                for j in 0..6 {
                    assert_eq!(shared[j].load(Ordering::Relaxed), buffer[j]);
                }
            }
        }
        println!("{:08x} {:08x} {:08x}", equal_mask(a, b), choose(a, b, x, y), erase_word(x));
    }
}
