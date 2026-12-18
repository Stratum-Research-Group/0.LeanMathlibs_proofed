# The Smith Normal Form of a Partitioned Matrix

> This formalization is of the published version of the paper (DOI `10.6028/jres.078b.002`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Morris Newman, *"The Smith Normal Form of a Partitioned Matrix"*, *Journal of Research of the National Bureau of Standards — B. Mathematical Sciences*, Vol. 78B, No. 1, January–March 1974, pp. 3–6.

## Main Results

All declarations live in `Papers.newman_smith_normal_form_1974` (`Papers/newman_smith_normal_form_1974/Main.lean`):

- **Theorem 1** (Smith normal form of a direct sum with coprime determinants):
  - `theorem1_snf_directSum`
  - `theorem1_snf_directSum_le` (explicit piecewise form for `r ≤ s`, Equation (1))
  - `theorem1_snf_directSum_pid` (principal ideal ring statement via `IsRelPrime`)
- **Theorem 2** (block upper-triangular reduction `[[A, T], [0, B]]` when `(det A, det B) = 1`):
  - `theorem2_equiv` (unimodular equivalence)
  - `theorem2_snf` (Smith normal form equivalence)
  - `theorem2_snf_of_factors` (explicit invariant factor product formula)
  - `theorem2_snf_pid` (principal ideal ring statement via `IsRelPrime`)
- **Counterexamples without coprimality** (p. 5):
  - `counterexample_newman_p5` (Newman's exact p. 5 counterexample: `[[4, 0], [0, 6]]` vs `[[4, 1], [0, 6]]`)
  - `counterexample_without_coprime` (minimal `2 × 2` counterexample: `[[2, 0], [0, 2]]` vs `[[2, 1], [0, 2]]`)
- **Replicated direct sum formula** (p. 5):
  - `snf_directSum_replicate` (`S(A ⊕ ⋯ ⊕ A) = α₁ I_k ⊕ ⋯ ⊕ α_r I_k` for `k` replicas)
- **Theorem 3** (general `t × t` block upper-triangular matrices with pairwise coprime diagonal block determinants):
  - `theorem3_equiv` (unimodular equivalence to `⨁ M_{ii}`)
  - `theorem3_snf_equiv` (Smith normal form equivalence)
  - `theorem3_snf_prod` (full SNF product formula `S(M_{11} ⊕ I) ⋯ S(I ⊕ M_{tt})`)
  - `theorem3_snf_pid` (principal ideal ring statement via `IsRelPrime`)
- **Non-vacuity witnesses**:
  - `nonvacuity_witness` (2-block witness over `ℤ`)
  - `nonvacuity_witness_three_blocks` (3-block witness over `ℤ` exercising `theorem3_snf_prod`)

## Formalization Notes

- Formalized in Lean 4 (`v4.36.0`) under the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and zero custom axioms.
- Following Newman's constructive algebraic proofs (using Bezout coefficients and adjugates), the main theorems are proved over an arbitrary commutative ring `R` using `IsCoprime A.det B.det`, with principal-ideal-ring corollaries (`*_pid`) stated via `IsRelPrime A.det B.det`.
- In Equation (1) of Newman (1974, p. 3), the final term in the printed display reads $\alpha_s \beta_r$ due to a typographical transposition of $r$ and $s$; the paper's immediately following factorization $S(I_s \dotplus A) S(I_r \dotplus B)$ yields $\alpha_r \beta_s$, which is the exact statement proved in `smithProdDiag_apply_ge` and `theorem1_snf_directSum_le`.

## Source & Attribution

- **Title:** The Smith Normal Form of a Partitioned Matrix
- **Author:** Morris Newman
- **Venue:** *Journal of Research of the National Bureau of Standards — B. Mathematical Sciences*, Vol. 78B, No. 1 (1974), pp. 3–6 (`doi:10.6028/jres.078b.002`)
- **License:** `CC-PDM-1.0` — Work of the United States Government (National Bureau of Standards), not subject to US copyright under 17 U.S.C. § 105.

