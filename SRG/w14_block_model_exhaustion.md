# Exhaustive $2^{29}$ Fixed-Point Sweep of the $w = 14$ Block Model

**Date:** 2027-01-02  
**Source:** `Rule30TailRigidityLimits.lean` (`WolframInstitute/Rule30PrizeKit`)  
**Script:** `fp_sweep.c` (12-thread, 64-bit bit-sliced C)

## Geometry
- Window: 29 cells (`-14..14`)
- Block length: `B = 873` ticks (`3 × 291`)
- Driving streams: `zs(false)`/`fs(false)` (kind 0) and `zs(true)`/`fs(true)` (kind 1) from `Rule30TailRigidityLimits.lean`
- Published start state (positive control): `A = 0x123b175`

## Exhaustive Result (`45.18s` over all $2^{29} = 536,870,912$ states)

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
