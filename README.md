# Project Trismegistus (`0,0,0,0`) — Proved in Lean. Running on Motor Drives & Microcontrollers.

> **Copull Proof Laboratory (Berlin)** — An independent `0,0,0,0` (`0` axioms · `0` imports · `0` word divisions · `0` mismatches) formal-verification and systems-engineering prototype developed and updated daily by Natsuki Yamaguchi. Each single-file Lean 4.36.0 crystal proves the mathematical law, discrete physical trajectory bounds, and fixed-width machine-word arithmetic as one chain, paired with zero-OS, zero-heap **Freestanding ISO C99** (`<stdint.h>` only) and **`#![no_std]` `#![forbid(unsafe_code)]` Safe Rust** (plus Verilog RTL, IEC 61131-3 PLC ST, and WebAssembly) engineered to run directly on microcontrollers (`AVR8`, `ARM Cortex-M0/M4`, `RISC-V RV32IM`) and motor-control systems.

**Perfect Lean (`∅` zero-import, zero-axiom Lean 4.36.0) · Congruent Proof (*合同証明* / *Kongruenzbeweis* · highest grade: `Perfect Lean Class Trismegistus`) · Freestanding ISO C99 & `#![no_std]` `#![forbid(unsafe_code)]` Safe Rust.**
`0` axioms · `0` explicit imports · `0` divisions in word kernels · `0` mismatches (`0` `unsafe` blocks in Rust · `0 B` heap).

Named after *Hermes Trismegistus* ("Thrice-Greatest"), **Project Trismegistus** connects three domains that software development usually verifies separately — **Mathematics × Physics × Machine/Information Space** — through two methods developed at our Berlin laboratory: **[Perfect Lean](#1-what-is-perfect-lean--zero-import-zero-axiom-verification-standard)** and **[Congruent Proof (*合同証明* / *Kongruenzbeweis*)](#2-what-is-a-congruent-proof-合同証明--kongruenzbeweis--perfect-lean-class-trismegistus-m1m7)**. From M7-verified fixed-width word kernels, we ship **[Freestanding ISO C99 and `#![no_std]` `#![forbid(unsafe_code)]` Safe Rust](#3-from-perfect-lean-to-freestanding-iso-c99--safe-rust)** (alongside Verilog RTL, PLC ST, and WebAssembly) that require no operating system or external libraries, run directly on microcontrollers and motor drives, and are cross-checked against identical test vectors across 8-bit, 32-bit, and 64-bit instruction-set models.

[What is Perfect Lean?](#1-what-is-perfect-lean--zero-import-zero-axiom-verification-standard) · [What is a Congruent Proof?](#2-what-is-a-congruent-proof-合同証明--kongruenzbeweis--perfect-lean-class-trismegistus-m1m7) · [Lean → C99 & Safe Rust](#3-from-perfect-lean-to-freestanding-iso-c99--safe-rust) · [Open-Problem Dispatches](#open-problem-contributions--formal-proof-dispatches) · [Pure Math](pure-math/) · [Selected Proofs](selected/) · [Physics-to-Lean](physics/) · [Industrial C99 & Safe Rust (MIT)](industrial-classic/) · [Quest Board](#open-quest-board--send-us-your-hardest-c99--lean-challenges) · [copull.ai](https://copull.ai)

---

## Core Methodology: Why Project Trismegistus Exists

### 1. What is `Perfect Lean`? (`∅` Zero-Import, Zero-Axiom Verification Standard)

> **Canonical Definition ([EN](https://copull.ai/perfect-lean.en.html) · [日本語](https://copull.ai/perfect-lean.html) · [Deutsch](https://copull.ai/perfect-lean.de.html)):** A single-file Lean 4.36.0 proof standard with zero explicit imports and zero axiom dependencies across every declaration (definitions and compiler-generated constants included), independently re-verified across five sequential checks (Gates 1–5: lexical screen, standalone Lean 4.36.0 kernel, leanchecker --fresh, all-constant empty-axiom ledger, and independent Rust kernel nanoda_bin), with Gate 6 (--elegance) additionally enforced on all standalone pure-math/ crystals and new v0.25+ releases.

In ordinary formal verification, importing large external libraries or calling standard automation tactics silently pulls foundational axioms (`propext`, `Quot.sound`, `Classical.choice`) into the proof term — even for elementary arithmetic. Paste these four lines into stock Lean 4.36.0 to see the difference immediately:

```lean
theorem auto   (a b : Nat) (h : a < b) : a + 1 ≤ b := by omega
theorem byHand (a b : Nat) (h : a < b) : a + 1 ≤ b := h
#print axioms auto    -- 'auto' depends on axioms: [propext, Quot.sound]
#print axioms byHand  -- 'byHand' does not depend on any axioms
```

Even with zero explicit `import` lines, Lean's prelude contains standard lemmas (such as `Nat.mul_assoc`) whose proofs depend on `propext`. Therefore, **all `95` distinct Lean 4.36.0 sources (`97` paths)** in this repository pass **Gates 1–5** below ([scripts/verify_zero_axiom.c](scripts/verify_zero_axiom.c)), and **all `28` standalone `pure-math/` crystals and new `v0.25+` crystals** additionally enforce **Gate 6 (`--elegance`)**:

| Gate | Check | Scope & What It Catches |
| :---: | --- | --- |
| **1** | **Strict Lexical Screen (`--strict-lexical`)** | All sources: rejects `import`, `axiom`, `sorry`, `admit`, and experimental markers before compilation. |
| **2** | **Standalone Lean 4.36.0 Kernel** | All sources: compiles the single self-contained `.lean` file with `0` warnings. |
| **3** | **Fresh Module Replay (`leanchecker --fresh`)** | All sources: independently re-reads and re-typechecks the stored `.olean` artifact from scratch. |
| **4** | **All-Constant Empty-Axiom Ledger (`∅`)** | All sources: inspects *every* constant in the module (definitions, theorems, and compiler-generated auxiliaries alike) and requires `axioms = []`. |
| **5** | **Independent Rust Kernel (`nanoda_bin`)** | All sources: replays the full transitive closure of public theorems in an independent type-theory checker written in Rust (`permitted_axioms = []`). |
| **6** | **Mechanical Elegance (`--elegance`)** | All `pure-math/` & `v0.25+` crystals: enforces `0` `maxHeartbeats`/`maxRecDepth` overrides, `0` mid-file `set_option`, `0` dead declarations outside the public root cone, and `0` unused propositional hypotheses ([scripts/elegance_score.c](scripts/elegance_score.c)). |

---

### 2. What is a `Congruent Proof` (*合同証明* / *Kongruenzbeweis*)? (`Perfect Lean Class Trismegistus`, M1–M7)

> **Canonical Definition ([EN](https://copull.ai/joint-proof.en.html) · [日本語](https://copull.ai/joint-proof.html) · [Deutsch](https://copull.ai/joint-proof.de.html)):** A single-file Perfect Lean verification method (highest grade: Perfect Lean Class Trismegistus, M1–M7) grounded in modular congruence y = x ⇔ (x ≡ y (mod m) ∧ 0 ≤ x < m): uniting the type-polymorphic mathematical law (M1–M3), discrete physical invariants and trajectory bounds 0 ≤ x < m (M4), division-free fixed-width word arithmetic mod m (M5–M6), and the bridge theorem (M7) proving exact true-value agreement across arbitrarily many updates.

*Origin of the Name:* Fixed-width machine arithmetic computes remainders modulo $m = 2^w$ ($x \equiv y \pmod m$), whereas physical safety requires exact integer equality ($y = x$). By elementary number theory, modular congruence lifts to exact equality as soon as the physical trajectory stays inside $[0, m)$:

$$y = x \iff \bigl(x \equiv y \pmod m \;\land\; 0 \le x < m\bigr)$$

Across all Copull publications and SSOT records, **Congruent Proof** (Japanese: **合同証明**, German: **Kongruenzbeweis**) is the canonical name for proving this congruence-plus-bounds chain inside one single-file crystal; crystals fulfilling all seven criteria **M1–M7** belong to **`Perfect Lean Class Trismegistus`**.

Proving an abstract mathematical theorem on $\mathbb{R}$ or $\mathbb{N}$ alone does **not** guarantee that a machine implementation behaves as intended. Systems break across **three distinct seams**:

1. **Mathematics → Physics (Discretization Drift):** A continuous harmonic oscillator conserves $q^2 + v^2$, yet a naive forward-Euler step `(q, v) <- (q + 0.1*v, v - 0.1*q)` multiplies $q^2 + v^2$ by `1.01` on every tick (`2.7048...` after 100 steps) even in exact arithmetic.
2. **Physics → Computer (Floating-Point Rounding Stall):** In IEEE-754 single precision (`float32`), `16777216.0f + 1.0f == 16777216.0f` — a position counter or integral accumulator silently freezes.
3. **Program → Machine (Fixed-Width Wraparound & Optimizer Elision):** `(uint8_t)(200 + 100)` wraps modulo `256` to `44`, and `memset(secret, 0, sizeof secret)` can be omitted by dead-store elimination under `-O2` when no later read follows.

A **Congruent Proof** closes these seams inside **one single Perfect Lean file** by proving seven linked layers (**M1–M7**):

| Layer | Realm | Role Inside the Single `Perfect Lean` Crystal |
| :---: | --- | --- |
| **M1** | **Mathematics** | Type-polymorphic master law (unconstrained by a fixed machine word size). |
| **M2** | **Mathematics** | Sharp necessary-and-sufficient (`↔`) threshold or explicit boundary counterexample. |
| **M3** | **Mathematics** | Universal quantification over all initial states, step counts $n$, and time-varying input streams. |
| **M4** | **Physics / Dynamics** | Discrete trajectory conservation law, Lyapunov decay, or invariant bound $0 \le x_n < m$ across all $n$ steps. |
| **M5** | **Machine Word** | Division-free fixed-width word kernel (`UInt8` / `UInt16` / `UInt32` / `UInt64`) built purely from `+`, `-`, `*`, bitwise shifts/masks, and comparisons (`rfl`-reducible, `0` heap, `0` floats). |
| **M6** | **Machine Word** | One-step exact evaluation theorem across all fixed-width machine word inputs. |
| **M7** | **The Congruence Bridge** | Combines **M4**'s trajectory bound ($0 \le x_n < 2^w$) with **M6** inside the *same* crystal to prove that **M5** never wraps modulo $2^w$ and equals the true mathematical/physical state after arbitrarily many updates. |

---

### 3. From Perfect Lean to Freestanding ISO C99 & Safe Rust

> **Canonical Pipeline:** Zero-OS, zero-heap Freestanding ISO C99 (<stdint.h> only) and #![no_std] #![forbid(unsafe_code)] Safe Rust implementations (alongside Verilog RTL, IEC 61131-3 PLC ST, and WebAssembly) built directly from M7-proved fixed-width Lean word kernels (M5) to run on microcontrollers (AVR8, ARM Cortex-M0/M4, RISC-V RV32IM) and motor-control systems, cross-checked against identical test vectors across five instruction-set models.

Because an **M5** kernel uses only unboxed fixed-width integer operations whose non-overflow range is proved by **M7**, the exact same arithmetic translates directly into **Freestanding ISO C99**, **`#![no_std]` `#![forbid(unsafe_code)]` Safe Rust**, **Verilog RTL**, and **WebAssembly**, which are then tested against identical input-output vectors.

Here is a real 4-target M5/M7 kernel live in this repository ([`industrial-classic/pkg-00-starter-sample/`](industrial-classic/pkg-00-starter-sample/), MIT-licensed) — a branch-safe one-count position rate limiter proved never to overshoot or wrap at `0` or `4,294,967,295` (`UInt32` rails):

**1. `Perfect Lean 4.36.0` ([`proof/Ramp.lean`](industrial-classic/pkg-00-starter-sample/proof/Ramp.lean) — `0` imports, `0` axioms, M1–M7 proved):**
```lean
def word (previous target up down : UInt32) : UInt32 :=
  if previous < target then
    if up = 0 then previous else previous + 1
  else if target < previous then
    if down = 0 then previous else previous - 1
  else previous
```

**2. `Freestanding ISO C99` ([`src/c99/word.c`](industrial-classic/pkg-00-starter-sample/src/c99/word.c) — `<stdint.h>` only, `0` heap, `100.0 / 100.0 SSS`):**
```c
/* SPDX-License-Identifier: MIT */
#include <stdint.h>

uint32_t trism_word(uint32_t a, uint32_t b, uint32_t c, uint32_t d) {
    return a < b ? (c != 0u ? a + 1u : a)
         : b < a ? (d != 0u ? a - 1u : a)
         : a;
}
```

**3. `Safe Rust` ([`src/rust/ramp.rs`](industrial-classic/pkg-00-starter-sample/src/rust/ramp.rs) — `#![no_std]`, `#![forbid(unsafe_code)]`, C-ABI compatible):**
```rust
// SPDX-License-Identifier: MIT
#![no_std]
#![forbid(unsafe_code)]

#[must_use]
pub const extern "C" fn step(previous: u32, target: u32, allow_rise: u32, allow_fall: u32) -> u32 {
    if previous < target {
        previous.wrapping_add((allow_rise != 0) as u32)
    } else if target < previous {
        previous.wrapping_sub((allow_fall != 0) as u32)
    } else {
        previous
    }
}
```

**4. `Synthesizable Verilog RTL` ([`src/rtl/word.v`](industrial-classic/pkg-00-starter-sample/src/rtl/word.v) — single-cycle combinational datapath):**
```verilog
module trism_word(input wire [31:0] a, b, c, d, output wire [31:0] y);
    wire [31:0] rising  = (|c) ? a + 32'd1 : a;
    wire [31:0] falling = (|d) ? a - 32'd1 : a;
    assign y = b > a ? rising : b < a ? falling : a;
endmodule
```

All three MIT-licensed embedded packages in [`industrial-classic/`](industrial-classic/) ship with **both Freestanding ISO C99 and `#![no_std]` `#![forbid(unsafe_code)]` Safe Rust** implementations verified against identical test vectors across instruction-set models for **`AVR8` (8-bit), `ARM Cortex-M0`, `ARM Cortex-M4`, `RISC-V RV32IM`, and `x86_64`**:
- **[`pkg-00-starter-sample`](industrial-classic/pkg-00-starter-sample/)**: [`proof/Ramp.lean`](industrial-classic/pkg-00-starter-sample/proof/Ramp.lean) → [`src/c99/word.c`](industrial-classic/pkg-00-starter-sample/src/c99/word.c) · [`src/rust/ramp.rs`](industrial-classic/pkg-00-starter-sample/src/rust/ramp.rs) · [`src/rtl/word.v`](industrial-classic/pkg-00-starter-sample/src/rtl/word.v) · [`.wasm`](industrial-classic/pkg-00-starter-sample/src/wasm/)
- **[`pkg-00-sha256-stream`](industrial-classic/pkg-00-sha256-stream/)**: [`proof/ShaStream.lean`](industrial-classic/pkg-00-sha256-stream/proof/ShaStream.lean) → [`src/c99/sha256.c`](industrial-classic/pkg-00-sha256-stream/src/c99/sha256.c) · [`src/avr8/sha256.c`](industrial-classic/pkg-00-sha256-stream/src/avr8/sha256.c) · [`src/rust/sha256.rs`](industrial-classic/pkg-00-sha256-stream/src/rust/sha256.rs) (`104`-byte streaming state, `0` heap)
- **[`pkg-00-wordguard`](industrial-classic/pkg-00-wordguard/)**: [`proof/WordGuard.lean`](industrial-classic/pkg-00-wordguard/proof/WordGuard.lean) → [`src/c99/wordguard.c`](industrial-classic/pkg-00-wordguard/src/c99/wordguard.c) · [`src/rust/wordguard.rs`](industrial-classic/pkg-00-wordguard/src/rust/wordguard.rs) (branchless 32-bit equality mask, selection, and verified zero-store erasure in recorded builds)

And in pure mathematics ([`pure-math/`](pure-math/)), M5/M7 `UInt64` Lean 4.36.0 proof kernels pair directly with all `6` standalone `100.0 / 100.0 SSS` ISO C99 certifiers in [`pure-math/c99/`](pure-math/c99/), each embedding the **unmodified `lean -c` scalar C99 slice** (`0` edited body lines, `0` divisions, `0` `lean_object*` runtime calls, verified for bit-exact parity across `x86_64`, `AVR8`, `ARM Cortex-M0`, `ARM Cortex-M4`, and `RISC-V RV32IM` bare-metal targets) alongside an independent exact-integer C99 oracle — including `l_FormalConjectures_KnuthCycles_torusStep64` in [`pure-math/c99/knuth_torus_cert.c`](pure-math/c99/knuth_torus_cert.c), `l_TaoS6Mub_kroneckerNonOrth64` in [`pure-math/c99/tao_s6_mub_cert.c`](pure-math/c99/tao_s6_mub_cert.c), `l_OpenAiQuarticQuery_verifyMarkovDecayHorizon64` in [`pure-math/c99/openai_quartic_query_cert.c`](pure-math/c99/openai_quartic_query_cert.c), `l_CriticalTriples_disjoint9__64` / `l_CriticalTriples_properTwoEdge64` / `l_CriticalTriples_properThreeEdge64` in [`pure-math/c99/erdos834_hypergraph_cert.c`](pure-math/c99/erdos834_hypergraph_cert.c), `l_FormalConjectures_Green14Bounds_tripleZero128__64` / `l_FormalConjectures_Green14Bounds_monoOneRun128__64` in [`pure-math/c99/green14_vdw_cert.c`](pure-math/c99/green14_vdw_cert.c), and `l_Crystal_Green22_avoidsPair53__64` / `l_Crystal_Green22_forced54Cycle9__64` / `l_Crystal_Green22_ThreeColours_colour773__64` / `l_Crystal_Green22_ThreeColours_avoidsPair773__64` in [`pure-math/c99/green22_sumprod_cert.c`](pure-math/c99/green22_sumprod_cert.c).

---

## Open-Problem Contributions & Formal Proof Dispatches

Machine-verified **Perfect Lean** theorems, **Congruent Proof** M5/M7 word kernels, algebraic obstructions, exact parameter counterexamples, and standalone pure-integer ISO C99 companion certifiers contributed toward active open mathematical and algorithmic problems — each with an explicit contribution tier, exact scope boundary, and cryptographic SHA-256 / SWHID provenance ([PRIORITY_CLAIM.json](PRIORITY_CLAIM.json)).

| Contribution Tier | Canonical Proof & C99 Certificate | Target Open Problem / Conjecture | Verified Scope & Open Boundary | Provenance Status |
| --- | --- | --- | --- | --- |
| **Full Hypothesis (H3) Closure**<br/>*(Active Open-Problem Core)* | [`TaoS6MubCore.lean`](pure-math/proof/TaoS6MubCore.lean#L6952)<br/>[`tao_s6_mub_cert.c`](pure-math/c99/tao_s6_mub_cert.c) | [Formal Conjectures #6918 · OpenQuantumProblems #13 (Tao S₆ MUB-6 Full H3 Closure)](https://github.com/google-deepmind/formal-conjectures/issues/6918) | Closes Hypothesis (H3) (taoNoThird, Brierley–Weigert 2009, cited as an external certificate hypothesis in mub6-triples-lean on #6918) 100% inside standalone zero-axiom Lean 4.36.0: proves over ANY ordered field R containing √3, √15 (covering ℝ and ComplexOver ℝ = ℂ) that every unbiased vector lies in the phase orbit of the 90 Brierley–Weigert roots (brierley_weigert_completeness) and that NO third MUB extends {I₆, H} across the entire monomial + Γ = {id, conj, T, †} equivalence orbit of Tao's S₆ (h3_tao_orbit_no_third_mub), paired with 5-ISA uint64_t kernel kroneckerNonOrth64 and pure-integer ISO C99 Q24 certifier. General dim-6 MUB existence across arbitrary Hadamard families remains open. | **Canonical Proof Published** · [Target ↗](https://github.com/google-deepmind/formal-conjectures/issues/6918) |
| **Exact Parameter & Witness**<br/>*(Active Open-Problem Core)* | [`E834.lean`](pure-math/proof/E834.lean#L51)<br/>[`erdos834_hypergraph_cert.c`](pure-math/c99/erdos834_hypergraph_cert.c) | [Formal Conjectures · ErdosProblems/834.lean (erdos_834.parts.ii)](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/834.lean) | Fills the open unlinked erdos_834.parts.ii formalization target: zero-axiom Lean 4.36.0 proof of the 9-vertex 3-critical 3-uniform hypergraph witness with minimum vertex degree ≥ 7 (arXiv:2512.24850 Appendix A), paired with division-free 5-ISA UInt64 M5/M7 edge-colouring kernels and ISO C99 certifier embedding the unmodified lean -c slice. Parts (i) and general chromatic hypergraph questions remain outside this witness. | **Canonical Proof Published** · [Target ↗](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/834.lean) |
| **Exact Parameter & Thresholds**<br/>*(Active Open-Problem Core)* | [`Green14Small.lean`](pure-math/proof/Green14Small.lean#L523)<br/>[`green14_vdw_cert.c`](pure-math/c99/green14_vdw_cert.c) | [Formal Conjectures · GreensOpenProblems/14.lean (Ben Green #14 · W(3,k) suite)](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/GreensOpenProblems/14.lean) | Suite (Green14Small, MixedFirst, MixedB..D): fills 20+ open unlinked W(3,k) van der Waerden lower-bound targets (k = 8, 10..19, 21..32, 34..39) plus exact values W(3,3) = 9, W(3,4) = 18, W(3,5) = 22 (with W(3,6) = 32 in selected/@14-lab-m14), paired with division-free 128-bit (2×UInt64) 5-ISA M5/M7 kernels and ISO C99 certifier embedding the unmodified lean -c slice. Asymptotic growth of W(3,k) as k → ∞ remains open. | **Canonical Proof Published** · [Target ↗](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/GreensOpenProblems/14.lean) |
| **Exact Parameter & Thresholds**<br/>*(Active Open-Problem Core)* | [`Green22Two.lean`](pure-math/proof/Green22Two.lean#L187)<br/>[`green22_sumprod_cert.c`](pure-math/c99/green22_sumprod_cert.c) | [Formal Conjectures · GreensOpenProblems/22.lean (Ben Green #22 suite)](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/GreensOpenProblems/22.lean) | Suite (Green22Formal, Green22Two, Green22Three): fills the open lower_nine target N₀(r) ≥ 9, proves exact 1- and 2-colour sum-product forcing thresholds N₀(1) = 9 and N₀(2) = 54, and establishes the 3-colour lower bound N₀(3) ≥ 774, paired with division-free 5-ISA UInt64 M5/M7 kernels and ISO C99 certifier embedding both unmodified lean -c slices. Asymptotic upper-bound questions for large r are stated separately. | **Canonical Proof Published** · [Target ↗](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/GreensOpenProblems/22.lean) |
| **Zero-Axiom Formal Core**<br/>*(Active Open-Problem Core)* | [`OpenAiQuarticQueryCore.lean`](pure-math/proof/OpenAiQuarticQueryCore.lean#L1624)<br/>[`openai_quartic_query_cert.c`](pure-math/c99/openai_quartic_query_cert.c) | [openai/math · Nearly Quartic Randomized-vs-Quantum Query Separation](https://github.com/openai/math) | Clean-room zero-axiom Lean 4.36.0 formalization (0% formalized in openai/math/lean/formalization.yaml) of all 5 discrete, algebraic, Walsh–Hadamard k-fold Forrelation witness/soundness, pivot-tree Markov expectation decay, Drucker–Shaltiel Bellman, and Huang hypercube pillars, paired with pure-integer ISO C99 certifier openai_quartic_query_cert.c. Continuum quantum amplitude amplification, continuous Yao minimax, and analytic Bansal–Sinha bounds are stated separately. | **Canonical Proof Published** · [Target ↗](https://github.com/openai/math) |
| **Complete Necessary & Sufficient Theorem**<br/>*(Active Open-Problem Core)* | [`Knuth.lean`](pure-math/proof/Knuth.lean#L6011)<br/>[`knuth_torus_cert.c`](pure-math/c99/knuth_torus_cert.c) | [Knuth's Directed 3D Torus Problem](https://www-cs-faculty.stanford.edu/~knuth/) | Complete zero-import, zero-Mathlib Lean 4.36.0 classification of Knuth's directed 3D torus (ℤ/mℤ)³ 3-Hamiltonian-cycle arc-decomposition problem (directed_torus_three_hamiltonian_cycles_iff): m = 2 impossibility, all odd m = 2k+1 ≥ 3, and all even m = 2k ≥ 4 yielding ∀ m ≥ 2, HasThreeHamiltonianCycles m ↔ 3 ≤ m, paired with division-free 5-ISA UInt64 router kernel torusStep64 (m7_torusStep64_full_cycle). Higher-dimensional d ≥ 4 tori lie outside this 3D theorem. | **Canonical Proof Published** · [Target ↗](https://www-cs-faculty.stanford.edu/~knuth/) |
| **Zero-Mathlib Minimalist Proof**<br/>*(Zero-Import Formal Showcase)* | [`E1033.lean`](pure-math/proof/E1033.lean#L36) | [Formal Conjectures · ErdosProblems/1033.lean (3n/2 variant)](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1033.lean) | 50-line zero-import, zero-Mathlib standalone Lean 4.36.0 counterexample (23 vertices, 133 edges, 4e > n², every triangle degree sum 34 < 34.5) to the 3n/2 variant. Asymptotic 2(√3 − 1)n bound is unaffected. | **Canonical Proof Published** · [Target ↗](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1033.lean) |
| **Exact Parameter & Thresholds**<br/>*(Zero-Import Formal Showcase)* | [`Law9435.lean`](pure-math/proof/Law9435.lean#L516) | [Equational Theories · Order-5 Magma Laws Blueprint](https://teorth.github.io/equational_theories/blueprint/order-5-austin-laws.html) | Suite (Law9435, Law7994, Law17260, OpenLaws): sharp smallest nontrivial model size 7 (≤ 6 excluded for arbitrary binary operations + 7-element witness) for Laws 9435 & 7994; sizes 2..5 excluded (≥ 6) + infinite free-tree model in Law17260 (finite size-583 model noted separately in kwv-max/E17260); and 12 Order-5 Laws Small-Model (≤ 4) Exclusion in OpenLaws. | **Canonical Proof Published** · [Target ↗](https://teorth.github.io/equational_theories/blueprint/order-5-austin-laws.html) |

---

## Instant Hands-On: Try `Perfect Lean`, `ISO C99`, and `Safe Rust` in Seconds

### 1. Check a 50-line `Perfect Lean` counterexample (`E1033.lean`)

In [pure-math/proof/E1033.lean](pure-math/proof/E1033.lean), joining nine independent vertices to a matching on fourteen vertices yields a 23-vertex, 133-edge graph in which every triangle has degree sum `34 < 34.5` (`3n/2` under `4e > n²`), refuting the three-halves variant of Erdős Problem `#1033`:

```sh
lean pure-math/proof/E1033.lean
```

### 2. Run the Pure-Integer ISO C99 Companion Certifiers (`Tao S₆`, `Knuth 3D Torus`, `Quartic Query`)

Every flagship open-problem proof in [`pure-math/proof/`](pure-math/proof/) ships with a zero-float, zero-dependency ISO C99 companion in [`pure-math/c99/`](pure-math/c99/):

- **Terence Tao's `S₆` Quantum MUB-6 Full `(H3)` Closure** ([`pure-math/proof/TaoS6MubCore.lean`](pure-math/proof/TaoS6MubCore.lean) + [`pure-math/c99/tao_s6_mub_cert.c`](pure-math/c99/tao_s6_mub_cert.c)): Proves over any ordered radical field containing `√3, √15` (covering `ℝ` / `ℂ`) that every vector unbiased to `{I₆, S₆}` reduces algebraically to the `90` Brierley–Weigert roots (`brierley_weigert_completeness`) and closes Hypothesis `(H3) taoNoThird` across the entire monomial + `Γ = {id, conj, T, †}` equivalence orbit of `S₆` (`h3_tao_orbit_no_third_mub`; general dimension-6 MUB existence across arbitrary Hadamard families remains open).
- **Donald Knuth's Directed 3D Torus Hamiltonian Decomposition** ([`pure-math/proof/Knuth.lean`](pure-math/proof/Knuth.lean) + [`pure-math/c99/knuth_torus_cert.c`](pure-math/c99/knuth_torus_cert.c)): Complete `∀ m ≥ 2` necessary and sufficient theorem (`directed_torus_three_hamiltonian_cycles_iff : HasThreeHamiltonianCycles m ↔ 3 ≤ m`) resolving both odd `m ≥ 3` and previously-open even `m = 2k ≥ 4`, paired with the division-free 64-bit Lean M5 router `torusStep64`.
- **Optimal Quartic Randomized-vs-Quantum Query Separation Core** ([`pure-math/proof/OpenAiQuarticQueryCore.lean`](pure-math/proof/OpenAiQuarticQueryCore.lean) + [`pure-math/c99/openai_quartic_query_cert.c`](pure-math/c99/openai_quartic_query_cert.c)): Proves all five discrete, algebraic, Walsh–Hadamard Forrelation, and finite-tree Markov/Bellman pillars with M5/M7 `UInt64` kernels (motivated by `openai/math` Family 284; continuous Hilbert-space amplitude amplification and Yao minimax boundaries stated explicitly).

```sh
# Tao S_6 MUB-6: Z[omega,v] exact algebra + Q24 5-torus interval sweep + 64-bit Lean SWAR kernel parity
cc -std=c99 -pedantic-errors -Wall -Wextra -Werror -O2 pure-math/c99/tao_s6_mub_cert.c -o /tmp/tao_s6_mub_cert && /tmp/tao_s6_mub_cert

# Knuth 3D Torus: exhaustive 1,679,616 m=2 refutation + division-free 64-bit Lean router (supports custom m, e.g. 50)
cc -std=c99 -pedantic-errors -Wall -Wextra -Werror -O2 pure-math/c99/knuth_torus_cert.c -o /tmp/knuth_torus_cert && /tmp/knuth_torus_cert 50

# Erdos #834, Ben Green #14 & #22, and Quartic Query Separation C99 certifiers
cc -std=c99 -pedantic-errors -Wall -Wextra -Werror -O2 pure-math/c99/erdos834_hypergraph_cert.c -o /tmp/e834 && /tmp/e834
cc -std=c99 -pedantic-errors -Wall -Wextra -Werror -O2 pure-math/c99/green14_vdw_cert.c -o /tmp/g14 && /tmp/g14
cc -std=c99 -pedantic-errors -Wall -Wextra -Werror -O2 pure-math/c99/green22_sumprod_cert.c -o /tmp/g22 && /tmp/g22
cc -std=c99 -pedantic-errors -Wall -Wextra -Werror -O2 pure-math/c99/openai_quartic_query_cert.c -o /tmp/oqq && /tmp/oqq
```

### 3. Compile & Replay a `#![no_std]` `#![forbid(unsafe_code)]` Safe Rust Kernel Against ISO C99

```sh
rustc --edition=2021 --crate-type=rlib --crate-name=ramp \
  industrial-classic/pkg-00-starter-sample/src/rust/ramp.rs -o /tmp/libramp.rlib
rustc --edition=2021 --extern ramp=/tmp/libramp.rlib \
  industrial-classic/pkg-00-starter-sample/src/rust/check.rs -o /tmp/ramp_rust_check
(cd industrial-classic/pkg-00-starter-sample && ./verify.sh)
```

---

## Daily Ship Log (Berlin Solo Lab)

- **`v0.25` · `2026-12-25` — Unified ISO C99 Verification Suite, `6` Diamond C99 Open-Problem Certifiers, MUB-6 `(H3)` & Knuth `∀ m ≥ 2` Closures & Gaming Pillar:**
  - Unified all repository verifiers, `63` edition runners, `61` exact-integer oracles, Wasm builders, and hygiene guards in **pure ISO C99** (`63/63` `./verify.sh` exact match against unmodified `receipts/experiment.json`).
  - Added **[pure-math/proof/TaoS6MubCore.lean](pure-math/proof/TaoS6MubCore.lean)** (`14` public root theorems, `1319` constants, `0` axioms in Lean 4.36.0 + 5-ISA verified `uint64_t` Kronecker SWAR kernel `kroneckerNonOrth64`) paired with **[pure-math/c99/tao_s6_mub_cert.c](pure-math/c99/tao_s6_mub_cert.c)**, closing **Hypothesis `(H3) taoNoThird`** (*OpenQuantumProblems/13*, `google-deepmind/formal-conjectures` `#6918`) **100% inside standalone Perfect Lean** across the full monomial + `Γ = {id, conj, T, †}` orbit of Terence Tao's `S₆`.
  - Upgraded **[pure-math/proof/Knuth.lean](pure-math/proof/Knuth.lean)** (`8` public root theorems, `584` constants, `0` axioms) paired with **[pure-math/c99/knuth_torus_cert.c](pure-math/c99/knuth_torus_cert.c)** to the **complete necessary and sufficient classification** of Knuth's directed 3D torus `(ℤ / mℤ)³` Hamiltonian decomposition for **all `m ≥ 2`** (`HasThreeHamiltonianCycles m ↔ 3 ≤ m`, resolving all even `m = 2k ≥ 4`) with division-free 5-ISA `UInt64` router `torusStep64`, plus `100.0 / 100.0 SSS` ISO C99 companion certifiers for Erdős `#834` ([pure-math/c99/erdos834_hypergraph_cert.c](pure-math/c99/erdos834_hypergraph_cert.c)) and Ben Green `#14` & `#22` ([pure-math/c99/green14_vdw_cert.c](pure-math/c99/green14_vdw_cert.c), [pure-math/c99/green22_sumprod_cert.c](pure-math/c99/green22_sumprod_cert.c)).
  - Added **[pure-math/proof/OpenAiQuarticQueryCore.lean](pure-math/proof/OpenAiQuarticQueryCore.lean)** (`21` public root theorems, `460` constants, `0` axioms) paired with **[pure-math/c99/openai_quartic_query_cert.c](pure-math/c99/openai_quartic_query_cert.c)**.
  - Launched the **Gaming & Deterministic Simulation** pillar, **Open C99 & Lean Quest Board**, Gate 6 (`--elegance`) in [scripts/verify_zero_axiom.c](scripts/verify_zero_axiom.c), 100-point `.olean`/C99 scorers ([scripts/elegance_score.c](scripts/elegance_score.c) & [scripts/c99_gate_score.c](scripts/c99_gate_score.c)), pure-C99 pre-upload hygiene guard ([scripts/leak_guard.c](scripts/leak_guard.c)), and Git/SWHID priority notary ([scripts/priority_swhid.c](scripts/priority_swhid.c)).
- **`v0.24` · `2026-12-24` — Standalone Pure Mathematics Shelf (`pure-math/`):**
  - Published `26` standalone Perfect Lean crystals spanning Erdős problems (`#18` at `n=56`, `#834`, `#939` collective `gcd=1` at `r=7,8`, `#1033` `3n/2` counterexample), Ben Green's problems (`#14`, `#22`), Knuth's directed binary cube (`m=2`), and Equational Theories order-five laws & finite separation spectra.
- **`v0.23` · `2026-12-23` — Initial Public Release (`63` Self-Verifying Congruent Proof Editions):**
  - Shipped `30` Selected Mathematics editions, `30` Physics discrete conservation & stability editions, and `3` MIT-licensed Industrial Classic embedded C99 & Safe Rust components (`sha256-stream`, `starter-sample`, `wordguard`) alongside live interactive WebAssembly/WebGPU exhibits at [https://copull.ai](https://copull.ai).

---

## Four Core Pillars

1. **Frontier & Classical Mathematics** ([selected/](selected/) + [pure-math/](pure-math/)): **62 distinct Perfect Lean 4.36.0 sources** by SHA-256 (`30` selected editions containing `34` distinct Lean files, plus `28` standalone pure-mathematics sources — `41` distinct hashes together with the [cross-reference table](pure-math/DUPLICATES.md)). Covers exact core theorems, sharp finite thresholds, and counterexamples across Erdős problems, Equational Theories, Ben Green's problems, Tao's `S₆` MUB-6 variety, Knuth's 3D torus decomposition, randomized-vs-quantum quartic query separation, kissing numbers, Shannon capacity of `C₇`, Lonely Runner, Feigenbaum/Lorenz dynamics, and IMO classics.
2. **Physics-to-Lean Migration Initiative** ([physics/](physics/)): **30 discrete conservation and stability Congruent Proof crystals** (`Perfect Lean Class Trismegistus`), migrating classical and modern physics laws into Perfect Lean + freestanding ISO C99 — discrete energy/enstrophy decay, circulation and helicity, shock direction, shallow-water well-balancedness, heat diffusion, discrete Boltzmann H-theorem, Carnot bounds, symplectic Verlet/Kepler integrators, quaternion top kinematics, Yee-mesh Maxwell power, Snell refraction, and Toda lattices (`P01..P15` pair fixed-width `8`/`16`/`32`-bit overflow-guarded machine kernels with exact readback; `P16..P30` pair arbitrary-precision base-256 `Radix` byte-slice kernels with exact discrete conservation laws) — always with explicit discrete-vs-continuum scope boundaries.
3. **Gaming & Deterministic Simulation**: Bit-exact, cross-platform integer physics and simulation building blocks engineered for zero-desync multiplayer lockstep, rollback/replay netcode, and versioned state snapshots in ISO C99, Safe Rust, WebAssembly (`.wasm`), and WGSL (`.wgsl`) — including fixed-point attitude rotations ([P18 quaternion top](physics/P18-lab-p18/)), area-preserving symplectic integrators ([P16 Verlet](physics/P16-lab-p16/), [P17 central forces](physics/P17-lab-p17/)), collision/interface impulse conservation ([P30 fluid–structure impulse](physics/P30-lab-p30/)), and bounded state-rate limiters ([starter sample](industrial-classic/pkg-00-starter-sample/)).
4. **Industrial & Embedded Freestanding ISO C99 & Safe Rust** ([industrial-classic/](industrial-classic/)): **3 MIT-licensed, zero-allocation components** engineered for motor drives, microcontrollers (`AVR8` / `Cortex-M` / `RV32IM`), PLCs (`IEC 61131-3 ST`), RTL (`Verilog`), Safe Rust (`#![no_std]`, `#![forbid(unsafe_code)]`), and freestanding WebAssembly:
   - [pkg-00-sha256-stream](industrial-classic/pkg-00-sha256-stream/) — split-invariant streaming SHA-256 (`104`-byte state, zero heap, C99 + AVR8 + Safe Rust).
   - [pkg-00-starter-sample](industrial-classic/pkg-00-starter-sample/) — branchless one-count setpoint rate limiter with exact arrival-time Congruent Proof (C99 + Safe Rust + Verilog RTL + Wasm + PLC ST).
   - [pkg-00-wordguard](industrial-classic/pkg-00-wordguard/) — 32-bit equality mask, selection, and verified zero-store erasure in recorded builds (C99 + Safe Rust + Wasm + PLC ST).

---

## Open Quest Board — Send Us Your Hardest C99 & Lean Challenges

Stuck on an integer kernel, fixed-point motor/MCU control law, deterministic game-physics invariant, or finite mathematical/equational core you want proved in **Perfect Lean** or paired via **Congruent Proof** with zero-dependency **ISO C99** or **`#![forbid(unsafe_code)]` Safe Rust**?

**Post a public challenge issue at:** https://github.com/copull-ai/proofs/issues

### Submission & Intellectual Property Terms

1. **Public Non-Confidential Specs Only:** Submit only public, non-confidential problem statements, mathematical formulations, or open-source links. Never post NDA-covered, proprietary, or third-party confidential code or secrets.
2. **Published Output Licences:** Clean-room solutions published in this repository carry the explicit licence stated in their folder or `.license` sidecar (`MIT` for designated starter/industrial-classic C99 & Safe Rust utilities, or `LicenseRef-NatsukiYamaguchi-Academic-NC-1.0` for research crystals).
3. **No Background IP Transfer & No Patent Grant:** Submitting a public quest grants permission to publish a clean-room formalization, counterexample, or C99/Rust kernel without transferring your background IP, and grants no express or implied licence under Copull's pending patent applications (*DPMA Patent Pending*).
4. **Commercial Licensing & Custom Synthesis:** For confidential commercial synthesis, custom silicon/MCU verification, or commercial production licences beyond evaluation, contact `contact@copull.ai`.

---

## What Is Here

| Collection | Contents | Terms |
| --- | --- | --- |
| [Pure mathematics](pure-math/README.md) | 28 standalone Perfect Lean 4.36.0 sources + 6 pure-integer ISO C99 certifiers | Academic and non-commercial evaluation (`LicenseRef-NatsukiYamaguchi-Academic-NC-1.0`) |
| [Selected mathematics](selected/) | 30 Congruent Proof editions (34 distinct Lean sources) with C99 kernels & exact C99 oracles | Academic and non-commercial evaluation, with additional choices on marked sidecars |
| [Physics](physics/) | 30 discrete conservation & stability Congruent Proof editions (30 distinct Lean sources) | Academic and non-commercial evaluation (`LicenseRef-NatsukiYamaguchi-Academic-NC-1.0`) |
| [Industrial classics](industrial-classic/) | 3 embedded multi-target editions (3 distinct Lean sources; ISO C99, Safe Rust, RTL, Wasm) | MIT |

Across the repository there are **95 distinct Perfect Lean 4.36.0 source files** by SHA-256 (**62 distinct mathematics sources** across `pure-math/` + `selected/`, **30 physics sources**, and **3 industrial-classic sources**) and **63 self-verifying Congruent Proof editions**. Every verification tool, test harness, exact-integer oracle, manifest checker, Wasm builder, SWHID priority notary, and hygiene guard in [`scripts/`](scripts/) is written in ISO C99.

---

## Verify Everything (ISO C99 & Lean 4.36.0)

```sh
# 1. Verify one Congruent Proof edition's manifest, metadata, C99 kernel, and exact oracle
(cd selected/@11-lab-m11 && ./verify.sh)

# 2. Run the ISO C99 repository hygiene guard
cc -std=c99 -D_XOPEN_SOURCE=700 -O2 -Wall -Wextra -Werror scripts/leak_guard.c -o /tmp/leak_guard
/tmp/leak_guard --self-test --root .

# 3. Verify all file digests across the repository and pure-math/
sha256sum --check --quiet SHA256SUMS
(cd pure-math && sha256sum --check --quiet SHA256SUMS)
sha256sum --check --quiet pure-math/selected.sha256

# 4. Compile every Perfect Lean 4.36.0 source and verify zero axiom dependencies (+ --leanchecker & Gate 6 --elegance)
cc -std=c99 -D_XOPEN_SOURCE=700 -O2 -Wall -Wextra -Werror scripts/verify_zero_axiom.c -o /tmp/verify_zero_axiom
/tmp/verify_zero_axiom --leanchecker --strict-lexical --elegance pure-math
/tmp/verify_zero_axiom --leanchecker --all

# 5. Run the 100-point pure-C99 portability/safety gate & Lean .olean Elegance Scorer
cc -std=c99 -D_XOPEN_SOURCE=700 -O2 -Wall -Wextra -Werror scripts/c99_gate_score.c -o /tmp/c99_gate_score
/tmp/c99_gate_score --gate --issues-only scripts pure-math/c99 industrial-classic physics selected
cc -std=c99 -D_XOPEN_SOURCE=700 -O2 -Wall -Wextra -Werror scripts/elegance_score.c -lm -o /tmp/elegance_score
/tmp/elegance_score pure-math/proof/E1033.lean
```

---

## Licences and Terms of Use

- **`industrial-classic/`**, **`scripts/`**, **`.github/`**, and root metadata: **MIT** licence. Keep copyright and permission notices in copies and substantial portions. MIT does not extend to other shelves or products, and grants no separate patent licence (including for pending applications).
- **`pure-math/`** (all Lean proofs & `pure-math/c99/` ISO C99 certifiers), **`selected/`**, **`physics/`**, and **`copull.ai` interactive `monuments/` exhibits**: Distributed under `LicenseRef-NatsukiYamaguchi-Academic-NC-1.0` — free for non-commercial personal and academic research, teaching, replication, and internal prototype evaluation. Commercial production use, product embedding, or third-party service deployment beyond evaluation requires a separate commercial licence (`contact@copull.ai`). No express or implied patent licence is granted. Marked files in `selected/` with an `OR` expression in their `.lean.license` sidecar may also be used under the listed non-commercial alternative.
- See [LICENSE](LICENSE), [REUSE.toml](REUSE.toml), [SECURITY.md](SECURITY.md), and [LICENSES/](LICENSES/).

### How to Cite (`BibTeX` & `CITATION.cff`)

Machine-readable citation metadata is provided in [CITATION.cff](CITATION.cff) (and per-edition `CITATION.cff` files). When citing a theorem or C99/Rust kernel, include the file path, fully qualified theorem name, and pinned SHA-256 digest:

```bibtex
@software{yamaguchi2026trismegistus,
  author       = {Yamaguchi, Natsuki},
  title        = {{Project Trismegistus: Perfect Lean 4.36.0 Congruent Proofs, Freestanding ISO C99, and Safe Rust}},
  year         = {2026},
  version      = {0.25},
  url          = {https://copull.ai},
  note         = {Repository: https://github.com/copull-ai/proofs}
}
```

---

## What Is and Is Not Claimed (Core-First Scope Honesty)

- **Exact Hypotheses & Core Scope Only:** Every theorem holds strictly under the definitions, word widths, and range guards written in its Lean 4.36.0 statement. We solve exact mathematical and physical cores and state unproved general cases openly — never conflating a specific parameter case, discrete invariant, or isolated-matrix variety with an unsettled general conjecture (for example, `TaoS6MubCore.lean` closes Hypothesis `(H3) taoNoThird` for the full monomial-`Γ` equivalence orbit of Tao's `S₆`, while general dimension-6 MUB existence across arbitrary Hadamard families remains open).
- **Finite & Cross-Target Checks:** Cross-language and instruction-set receipts cover the recorded input sets; physical hardware timing is stated only where a measurement record explicitly measures it. Compiler and silicon behavior outside the verified instruction-set harnesses remain separate verification steps.
- **Priority Records:** `spec/PRIORITY_CLAIM.json` records what was proved and when local receipts were written.

---

## Editions

The three `industrial-classic` digests below match the ISO C99 & Safe Rust MIT distribution ZIP archives hosted at https://copull.ai/#downloads; the remaining 60 rows record the initial `v0.23` edition archive identifiers. Use root [SHA256SUMS](SHA256SUMS) and each edition's `receipts/SHA256SUMS` to verify every file in this Git tree, and consult each edition's Lean statements and `proof/scope.json` for exact hypotheses and scope.

| Folder | Title | SHA-256 of the archive |
| --- | --- | --- |
| `industrial-classic/pkg-00-sha256-stream` | One digest, any split. | `56b44f47e8410393bb909bb50c0ff6560118cd3fe15cebb6ea3f591fa5b098bc` |
| `industrial-classic/pkg-00-starter-sample` | One-count rate limiter | `5b2e68a3058b4530fbdfb55f232acb3acde4eeaf81ec998b9b0d5fa19ea329e9` |
| `industrial-classic/pkg-00-wordguard` | 32-bit match, select and clear | `167a994a514907c203df0e36cfc9d341620cc60fd3c42d73ac01adb3d2c2b9fe` |
| `physics/P01-lab-p01` | Energy loss in a two-mode shear | `da2eed6f69b0a3a21fb5bf33a8fc5d694597f7472c18a04f45e685b0c89f5326` |
| `physics/P02-lab-p02` | Circulation and helicity on two loops | `0eecc1dbadf99602ac76242c70afff85767e192a1f7cf4cbf84b609177a2b1f8` |
| `physics/P03-lab-p03` | A divergence-free projection on a triangle | `9a5715ec1cb6f0e03343025e0cebfbff39ccddd237635f34ed2d0dd351f41276` |
| `physics/P04-lab-p04` | A one-step vorticity threshold | `706a8d146f3bac926eef8887a9bacf5f000855a452da004b450956b061ab2206` |
| `physics/P05-lab-p05` | Head and boundary extrema in a streamtube | `163b012ad6c881d8b93b9748c3a1990692ff1d6fa5f13ff53b90a1d3c1ab7af4` |
| `physics/P06-lab-p06` | Direction of a stationary shock | `85152f80efa8e8006f0e9f6ad5becf2d96efe0abc53c68af57048b0ccf6fc0d5` |
| `physics/P07-lab-p07` | Two-speed fluxes and positivity | `e34a40ffc2b334148eac162e646bc7ea25c026348655b609d7dbeb18a9d794ce` |
| `physics/P08-lab-p08` | Advection and its causal cone | `7eb5e7829ef5c195d24ab8025b77b6b82bd4bab8ad05fa869d614efeced78d59` |
| `physics/P09-lab-p09` | A lake at rest over a step | `8525ecc762535c8c17b6f617a9da54080e547e49bc552c8db4af1b77b2643745` |
| `physics/P10-lab-p10` | Expansion fans and vacuum | `ea36579071e8d41351d852ac4b9e6ea65615fc74392e8c6b4a25cafab0d126f9` |
| `physics/P11-lab-p11` | Heat on a periodic grid | `679530c9c7f92672851417c821c5221b29b6723bee0a32f03462f0728d8fac7d` |
| `physics/P12-lab-p12` | A discrete H theorem for four directions | `2ebdef4dad67d18944bfd57613cd0ac34919b43f661aba0c0c830129964fec71` |
| `physics/P13-lab-p13` | Heat exchange and the Carnot bound | `af9f59b83c101814e707155f5d59a9dd6247c112b48c53e01f6f5d06d117285b` |
| `physics/P14-lab-p14` | Péclet threshold and amplification | `4f7c0cd011cf08bd3f6cafe97e7684bcd661f1fafd89f1e3ce9aa8deba78496f` |
| `physics/P15-lab-p15` | Detailed balance and relative entropy | `d8e1fcdc3874592c14f236b27e84b462860b385ce90e693594a0d2248ab52f8a` |
| `physics/P16-lab-p16` | Area and the Verlet invariant | `2d804c925b31a56d9dc1dc687658606463975fcdf4904118e0d3940882d31582` |
| `physics/P17-lab-p17` | Central forces and swept area | `a904300d1a374811897a2a78da27ce6e088a4d37d2ce12b838cdb71367cd5488` |
| `physics/P18-lab-p18` | Quaternion update for a symmetric top | `069e06bd30e18300a25ceacf0c5d954b7b2451123d190df47b577090127ca802` |
| `physics/P19-lab-p19` | Straight-line constraint and work | `b8e9502e771ac6263703f147f0569afeca019a41449ffa4d4036a82530076e33` |
| `physics/P20-lab-p20` | A Jacobi level and a trapping box | `6ffb957cae352800a097893d5e59ff61c5821cb50d221aec878a0e38faa4c15b` |
| `physics/P21-lab-p21` | Flux and power on a Yee mesh | `82c2113a47b81e384510ca8d34a12e9d9264b3ac01af8f2d5e1d04b6d0a47dfd` |
| `physics/P22-lab-p22` | Magnetic flux through a moving surface | `2360ecf810df5a75639dd9b4a76dad5132ac976d4c11a518bde3ecc77bc5d77c` |
| `physics/P23-lab-p23` | Two-way scattering and power | `631558d37c78fe0caa8554bf5790586df4daf5d9a5f8c27c918ac7bd74177b7b` |
| `physics/P24-lab-p24` | Tellegen’s theorem and nodal balance | `820de9c2fccb6f83967a51b25d268c811479d56bd8e9e2a617129b826620e131` |
| `physics/P25-lab-p25` | Snell refraction and the critical angle | `a2a7eaa51273471eb6ab179ea923a9e02cd583e8ecd1815a21298df229fc61c6` |
| `physics/P26-lab-p26` | Virtual work in a clamped bar | `3f2298e00ae76a0f6bd97be7dd2cdf1ac8dfe45d9bf59891dee24e63593cb266` |
| `physics/P27-lab-p27` | Probability and current at two sites | `9c8e77d98b869b737f1da373cd585fe06340b0951cc614a5bd105767b2ac4be1` |
| `physics/P28-lab-p28` | Amplitude damping with an auxiliary system | `84e48874f38df178edb8a3a23617fdc47683544dcfc22d0e4e84cd8244e5c5b4` |
| `physics/P29-lab-p29` | An open three-site Toda lattice | `3e1eee6ab58c89574522d2ed2cd146cf88587af5ff299f25183f16eb26766f00` |
| `physics/P30-lab-p30` | Impulse at a fluid–structure interface | `e9f2fcabdd86d8982242798568d52e02fa5a16fcc32a0829234f605e9e690965` |
| `selected/@01-lab-m01` | Erdős #231 · Abelian squares | `21c62be124d37fdc44819ea9352067ff44852ad0dedb492bd8eceac5dc231057` |
| `selected/@02-lab-m02` | Erdős #493 · Product minus sum | `9548b7055f373103fbdebee4b69956cc15bfea96fabc6d239a6dd1f2f40c7fdb` |
| `selected/@03-lab-m03` | Erdős #619 · Diameter two | `1e5be0e65d698a98164516737109e1d6f86aa93fb79f14b68f87d84ebea1495c` |
| `selected/@04-lab-m04` | Erdős #645 · Sparse progressions | `4dd0c3b41002914f325df73807380e92295eb5a4af4d1534c358b090b83684de` |
| `selected/@05-lab-m05` | Erdős #674 · xˣ yʸ = zᶻ | `97cfc4319ba676d3c470e3fdba359d260fc65852d034ae66325b45ebc53f98a7` |
| `selected/@06-lab-m06` | Erdős #794 · Harris hypergraph | `53c60862258dd000bd29affaa618058f3c9588f32f33caf87314f2ab66ba747f` |
| `selected/@07-lab-m07` | Erdős #878 (iii) · Prime powers | `401fa5eba0259064d3a2ae367d0019baa28ad77f0205270616dbc0988e8a0ef9` |
| `selected/@08-lab-m08` | Erdős #939 · r = 7, 8 | `1a379476fc789b68e9a509cfae680b2e67f42415a8945a88343ddbd6a6f7f462` |
| `selected/@09-lab-m09` | Erdős #441 · LCM families | `7a76ad11401011a3fb9d76d30487a139b7cdc00535255fceaa652255c5dbfdd6` |
| `selected/@10-lab-m10` | Erdős #150 · Erdős–Nešetřil | `b6413554de0c504c5bc4f52036afc40198267c3235374e2c9b38453c9d3e372e` |
| `selected/@11-lab-m11` | Equational Theories · #677 ⇏ #255 | `9a77f48b881050effbe636c53909e075ea5d4699cfef5f061cdd961e400fe6bf` |
| `selected/@12-lab-m12` | Tao S₆ · Mutually unbiased bases | `ef60903908f6090b3959a100ecc51d22cbafb20509c2d53d1cfc8ec0254ef1f7` |
| `selected/@13-lab-m13` | Tao · Explicit analytic number theory | `fe7463662ad0bde8f0f4c0ffcd31e0e93202087ed06895ea46061f966704c2ba` |
| `selected/@14-lab-m14` | Ben Green #14 · W(3,6) = 32 | `512b55222caa91fab4ac0995a09cf6abb55af61e82d9e632a6058f9eecc73791` |
| `selected/@15-lab-m15` | MathOverflow #75792 · ‖3ⁿ‖ = 3n | `c8dbd2000841ffc2cf42b236af1106af951c8df8cba12eb04fa7f8abd0efc894` |
| `selected/@16-lab-m16` | Lonely Runner · k = 6 | `47155b9028fe4aae8f6c669af3ab74c6289872ce5acc564b28d8775bddddc99d` |
| `selected/@17-lab-m17` | Lonely Runner · k = 5 (Doubled-Step Subtraction Test) | `f2aa25a6205ce20355aa357e5468330f3bab0b608449216ab61cc8bf4a2e703d` |
| `selected/@18-lab-m18` | Musin · Kissing numbers 12, 24 | `edbc71dd9d7a9c6953d6cc9428c2d8273251567a6b47fb73519e5136fdb9de96` |
| `selected/@19-lab-m19` | Shannon capacity · C₇ | `8896772206301b4f9e24eca8f3f7b51618d4d6fe02a72318720905659dc0ace0` |
| `selected/@20-lab-m20` | Feigenbaum · Universality | `58a895c84367581776908763740184cc84820d2d9e715e4f9baaa77d082d42ee` |
| `selected/@21-lab-m21` | Lorenz · Hyperbolic cones | `a58113c021042598bf56a82c2e61e187efa2c00a2b3e21e4249c5edbeda83b19` |
| `selected/@22-lab-m22` | Barrington · Razborov–Smolensky | `7d93666fd269409bd3cb868589573389ee90aadf069988d61b518c9dfc9e45ef` |
| `selected/@23-lab-m23` | Fermat’s two-square theorem | `7d5c34b38c07780826db770aeeacb8df2d016dd792c7775c4b4ff2721ba07b07` |
| `selected/@24-lab-m24` | Sylvester · Frobenius coin problem | `a9a5db0c8815cf5fe8a0e82343d193db62bd61741e6bad1bb8c50fe7f4341ab3` |
| `selected/@25-lab-m25` | Erdős–Szekeres · Monotone subsequences | `6953227e90a333e400019323bfe7d6b9a53ac25777470ac68ec58ee165ac638d` |
| `selected/@26-lab-m26` | Wilson · Primality | `c20a0c4c3584e65f31bdafda203ec0d91cb2f68a9d802d43a7d362cdb8355cff` |
| `selected/@27-lab-m27` | Pell · Brahmagupta | `e3732ba5d715911522aa200c75d0a0052e01a7b70eae36707867e0d74ac73fa4` |
| `selected/@28-lab-m28` | IMO 1988 · P6 | `1d710c75ba24a649b8b9c076e4bf29b2bdc41d5d58b6e0f5873ac14fc2f64021` |
| `selected/@29-lab-m29` | IMO 1977 · P6 | `94fc1810a64cf9604a4da64495657e2ce34b49fa87846dcd2e6afeeabf4d8924` |
| `selected/@30-lab-m30` | IMO 2001 · P6 | `95fb7ed1698614a496f6113f1978aa72995730895302e0997b65f265532a0fd5` |
