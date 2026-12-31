# Head and boundary extrema in a streamtube

Trace which local conditions keep head and the magnitude of flux constant across changing sections.

## Reproduce the update

Compute 2p+v² and Av at each section. Compare the potential at every point with both endpoint values.

With an ISO C99 compiler on a POSIX host (zero Python required), run ./verify.sh in the extracted folder. The replay checks saved cases and additional boundaries. This host experiment does not require Lean.

## A check by hand

Areas 1,2 and potentials 0,4,6 give speeds 4,2. Pressures 1,7 yield twice-head 18 and flux 4 in both sections.

## Assumptions

Sections are one unit apart with positive areas. With pressure per density p and speed v, require 2p+v(v+w)=2q+w(v+w) between neighbors.

## Limits

Interior potentials must be area-weighted harmonic. Speed equals the absolute adjacent potential difference. Gravity and friction losses are excluded.

## Functions and input order

Arguments and results are unsigned. The number gives the width in bits. Parentheses give argument order.

crestWord → copull_bernoulli_crest(old u8, potential u8) → u8

fluxWord → copull_bernoulli_flux(area u8, speed u8) → u32

headWord → copull_bernoulli_head(pressure u16, speed u8) → u32

## What was checked

Find the Lean 4.36.0 source and the selected declarations under proof/. The theorems concern values under the stated assumptions. See receipts/ for the tested relation to the C99 code. Device numbers are column maxima from separately linked generated C entries. Hardware timing and convergence to a continuum are outside this result.

Lean 4.36.0  ·  StreamTube  ·  67 constants
