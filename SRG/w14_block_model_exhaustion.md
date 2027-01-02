# Exhaustive $2^{29}$ Fixed-Point Sweep of the $w = 14$ Block Model

**Date:** 2027-01-02  
**Source:** `Rule30TailRigidityLimits.lean` (`WolframInstitute/Rule30PrizeKit`, `main` @ `a2dbf4de`, blob `b76c7ae8`)  
**Script:** `fp_sweep.c` (12-thread, 64-bit bit-sliced C)

## Geometry
- Window: 29 cells (`-14..14`)
- Block length: `B = 873` ticks (`3 × 291`)
- Driving streams: `zs(false)`/`fs(false)` (kind 0) and `zs(true)`/`fs(true)` (kind 1) from `Rule30TailRigidityLimits.lean`
- Published start state (positive control): `A = 0x123b175`

## Exhaustive Result (`45.18s` over all $2^{29} = 536,870,912$ states)

Bit convention. The 29-bit index is a plain integer with bit `k` = cell `k`, LSB = cell `0`, with no interleaving and no reversal: cells `0..5` are the lane bits and cells `6..28` the chunk bits, `index = (c << 6) | b` (`fp_sweep.c` lines 49–72). Cell `0` is the `zs`-driven boundary and cell `28` the `fs`-driven boundary (`fp_sweep.c` lines 22 and 26). Window orientation: cell `k = k - 14`, so bit `0` is `-14` and bit `28` is `+14`, fixed operatively by `Rule30TailRigidityLimits.lean` (`main` @ `a2dbf4de`) inside `board` at lines 104–106 (`z` at `i < -14`, `mid.testBit (i + 14).toNat` at `-14 ≤ i ≤ 14`, `f` at `i > 14`; docstring at line 62).

- **Kind-0 fixed points (`|FP(kind 0)| = 5`):**
  - `0x123b175` (`A`, control)
  - `0xd527b81`
  - `0xeecccff`
  - `0x1228f6c9`
  - `0x13105ef5`
- **Kind-1 fixed points (`|FP(kind 1)| = 2`):**
  - `0x123b175` (`A`, control)
  - `0x1118386f`
- **Common fixed points (`|FP(kind 0) ∩ FP(kind 1)| = 1`):**
  - **`{0x123b175}` (`{A}` only)**

## Scope & Caveat
`A = 0x123b175` is the unique common fixed point of the two `w = 14, B = 873` block maps across all $2^{29}$ states. Together with the ratchet obstruction on aperiodic kind sequences at `A`, this closes the `w = 14, B = 873` block-model family for `SelfRigid`.

This says nothing about `SelfRigid` itself: it rules out only this block-model family of constructions.
