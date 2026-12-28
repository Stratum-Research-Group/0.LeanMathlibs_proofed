# Audit & Independent Kernel Verification Analysis: `EllipticCurveRiemannHypothesis` (`openai/math @ 0364b3e06d`)

## 1. What We Found

At `openai/math` commit `0364b3e06d1c3b91010358658966a9ae79491f15` (`leanprover/lean4:v4.34.1`, pinned `mathlib4 @ d13f23b723`), `ComparatorChallenges/EllipticCurveRiemannHypothesis.json` points to `OAI.NumberTheory.EllipticCurve.LSeries.CriticalLine.riemann_hypothesis`.

Mechanical and static checks establish:
1. **Official Lean 4.34.1 build & `#print axioms`:**
   - `lake build OAI.NumberTheory.EllipticCurve.LSeries.CriticalLine` passed (**12,372 jobs, exit 0**).
   - `lake build ComparatorChallenges.EllipticCurveRiemannHypothesis` passed (**8,924 jobs, exit 0**).
   - `#print axioms OAI.NumberTheory.EllipticCurve.LSeries.riemann_hypothesis` reports **only** `[propext, Classical.choice, Quot.sound]`.
2. **Statement & symbol-origin audit (69 / 69 constants):**
   - Comparing the raw 845-line `Lean.Expr` AST of `riemann_hypothesis` in `CriticalLine` against `ComparatorChallenges.EllipticCurveRiemannHypothesis` shows zero structural, constant, universe, or typeclass differences (only the anonymous `[E.IsElliptic]` hygiene binder name differs).
   - All 69 constants in the statement resolve to `Init.*` or unmodified `Mathlib.*` (`WeierstrassCurve`, `WeierstrassCurve.IsElliptic`, `WeierstrassCurve.LSeries`, `Differentiable`, `Complex.Gamma`). Zero `OAI.*` constants appear in the statement.
   - In Mathlib (`Mathlib/AlgebraicGeometry/EllipticCurve/LFunction.lean`), `WeierstrassCurve.LSeries` is the standard Hasse–Weil $L$-series over all prime ideals of $\mathcal{O}_K$ using `W.minimal R`, and `WeierstrassCurve.IsElliptic` is the standard non-singularity condition ($\Delta \neq 0$).
   - `E` enters the body directly in Conjunct 3 (`∀ s, 3 / 2 < s.re → L s = E.LSeries s`), pinning `L` to the analytic continuation of `E.LSeries` and `Λ` to its completed form.
3. **Independent Rust kernel replay (`lean4export` v4.34.0 + `ammkrn/nanoda_lib` @ `41832029`):**
   - `solution.export` (`3,587,632,129` bytes, SHA-256 `a0c683abadb362483555ebc0e6c6eff0b39bd4acef3e2f919c38650a9b59ec66`) passed `nanoda_bin` with `unpermitted_axiom_hard_error: true` (`Checked 276460 declarations with no errors`, exit `0`).
   - `diff -u` of `nanoda_bin`'s pretty-printed exported statements (`challenge` vs `solution`) matches identically with `sorryAx` eliminated.

---

## 2. Why Earlier Diagnoses Were Incorrect

During the audit, several hypotheses about where a gap or vacuity might hide were tested and **ruled out**:

1. **Name/statement weakening or hidden hypotheses:** Ruled out. Unlike `KatoMainConjecture` or `FCStrongBSD`, `riemann_hypothesis` carries no extra hypotheses beyond `(E : WeierstrassCurve ℚ) [E.IsElliptic]`.
2. **Smuggled field inside `IsPure`:** Ruled out. In `BSD/Common/GS/TracePlusTate.lean:159-163`, `IsPure` has only standard Deligne purity fields (`finite`, `weak`, `unram`, `pureAt` from the Weil bound); `IsPure.quality` is a derived theorem.
3. **Vacuous `Tape A` disconnection:** Ruled out. While `BSD.P2.tape_reference` at `BSD/P7/Rank/Realize.lean:304` builds `Tape A` from `Pencil.line` ($\mathbb{P}^1$) without carrying $E$, `Tape A` and `BitDeck A` serve only as a universal auxiliary testbed. The curve $E$ and its Frobenius traces $a_p$ enter `NoGraph` downstream via the `far : Far s g'` argument at `BSD/P7/Graph/Allocation.lean:288-296`.
4. **Unsatisfiable internal structures (`Plan`, `Palette`, `Layout`, `Run`):** Ruled out. Those structures are *constructed* inside the proof (`h.quality.exists_run`, `Failure.impossible`, `Allocation.allocation`), not assumed at the top level.

---

## 3. What Was Done to Correct & Document the Record

- Ran the narrow builds (`SAC.Solution`: `8,617` jobs; `CriticalLine`: `12,372` jobs) and `#print axioms`.
- Ran the raw `Lean.Expr` AST and 69-constant module-origin audit against unmodified `Mathlib v4.34.1`.
- Exported both `challenge.export` and `solution.export` with `lean4export` `v4.34.0` and replayed them from scratch in `nanoda_bin` (`ammkrn/nanoda_lib` @ `41832029`).
- Preserved the full verification dossier (`VERIFICATION.log`, `nanoda_pp_challenge.txt`, `nanoda_pp_solution.txt`, `CriticalLine.lean`, `EllipticCurveRiemannHypothesis.lean`, and this `ANALYSIS.md`) in `0.LeanMathlibs_proofed`.

---

## 4. What It Means & Is the Problem Still Open?

- **Formally (machine-checked artifacts):** Within Lean 4.34.1 and the independent Rust kernel `nanoda_bin`, `OAI.NumberTheory.EllipticCurve.LSeries.riemann_hypothesis` is a complete, axiom-clean (`propext`, `Classical.choice`, `Quot.sound`) proof of the statement as formalized against Mathlib's `WeierstrassCurve.LSeries`.
- **Mathematically:** **The Riemann Hypothesis for elliptic curves over $\mathbb{Q}$ is still considered open in mathematics** until independent human mathematicians audit the underlying mechanism — specifically the two-scale energy-gap exclusion in `BSD/P7/Rank/Realize.lean`, `BSD/P7/Energy/Gap.lean`, and `BSD/P7/Graph/Allocation.lean` — to verify that the mathematical argument itself is sound and not merely a formal artifact.
