# SHA-256 for streamed files

**Verification scope.** The handwritten C and Rust sources are reference
implementations tested against arithmetic models and test vectors. Replaying a
test relies on the harness, toolchain and execution environment. The Lean
theorems establish arithmetic properties in the model. Equivalence of the
C or Rust compiler output to that model, hardware constant-time execution
and physical erasure of memory remain outside the proof.

## Verify while reading
Feed each chunk into the same context in arrival order. Finalize once. The bytes a followed by bc give the same digest as abc in one call. The first four output bytes are ba 78 16 bf. Compare all 32 bytes with a value obtained through a trusted channel. A digest alone does not establish who published the file.

```c
#include "sha256.h"
int digest_of(const uint8_t *input, size_t n, uint8_t out[32]) {
    sha256_ctx ctx;
    return sha256_init(&ctx) && sha256_update(&ctx, input, n)
        && sha256_final(&ctx, out);
}
```

To stream a file, repeat sha256_update between initialization and finalization. Check each return value. A zero indicates failure. Keep the input, output and context disjoint and prevent concurrent access to the same context. Initialize again before the next message.

## What the proof covers
Given m+n = 64q+r with 0 ≤ r < 64, splitBatch identifies all eight 32-bit words produced by a split read and a padded batch computation. A 55-byte tail fits in one final block. A 56-byte tail needs two. Serialize each result word most significant byte first.
This implementation covers whole bytes in SHA-256 as specified in FIPS 180-4. Keep the total below 2 to the power 61 bytes, each update at or below 4,294,967,295 bytes and within the device address space. The Lean model includes rotations, choice, majority, modular addition and 64 rounds per block. The constants, serialization and individual implementations have separate checks. No standards certification or cryptographic strength claim is made.

## Choosing an interface
C99 requires eight-bit bytes and unsigned int no wider than 32 bits. Use update and finish on a sha2::sha256 object in C++20. In Rust, use Sha256::new, update and the consuming finalize. The Rust library uses no_std and forbids unsafe code. Check for compiler support routines for bounds checks and memory operations at link time.
Each Wasm instance has a single stream and 196,608 bytes of fixed memory. After sha_init, copy at most 65,536 bytes to the offset returned by sha_input and call sha_update with the byte count. Check that sha_final returns a nonzero offset before copying 32 bytes. Make the copy before reinitializing.
WGSL runs one workgroup per dispatch. Binding 0 starts with a 32-bit count, followed by bytes packed low byte first. Binding 1 holds the eight result words. Supply the byte count to main for automatic padding. For compress_stream supply complete 64-byte blocks and the block count. The caller initializes the chain and provides padding including the big-endian bit length.
On RTL and PLC, reset first. Transfer one byte when ready, then assert finish alone on a ready cycle. Do not combine valid and finish. Done and error persist until reset. Read the eight words starting with the most significant.

## Reproduce the checks
Run ./verify.sh in the unpacked directory to check the file inventory and compare 1,661 C99 input and split cases against the independent C99 FIPS 180-4 reference oracle using an ISO C99 compiler (zero Python required). Pass an independently saved inventory digest with --manifest. To run the C99 streaming test harness directly with AddressSanitizer and UndefinedBehaviorSanitizer:
```sh
cc -std=c99 -D_XOPEN_SOURCE=700 -O2 -Wall -Wextra -Werror src/test.c -o /tmp/sha_test && /tmp/sha_test --sanitize
```
The AVR8 simulator compared 316 pairs of different inputs with matching lengths and split positions, including the original 24 pairs. Cycle counts matched for the SDK and for the entire call. These measurements do not bound physical timing. The SM75 results come from CPU interpretation of intermediate instructions.
The terms of use are in spec/LICENSE.txt. The external test tools are not included.

## ATmega328P integration

Use src/avr8/sha256.c in place of src/c99/sha256.c with the common header. Reading all 288 table bytes directly from flash leaves zero static SRAM for tables. With -Os the SDK occupies 3,248 bytes, or 3,540 bytes with the probe. Peak observed stack pointer displacement was 511 bytes. Reserve space separately for output and interrupts. The test ELF omits the firmware reset and startup routines.

```sh
avr-gcc -mmcu=atmega328p -std=c99 -Os -fno-tree-forwprop -Isrc/c99 -c src/avr8/sha256.c
```
