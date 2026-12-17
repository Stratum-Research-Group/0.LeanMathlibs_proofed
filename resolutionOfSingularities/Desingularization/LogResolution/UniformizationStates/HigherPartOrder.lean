import Desingularization.LogResolution.UniformizationStates.LinearHigherDecomposition
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap

section
variable {K : Type u} [Field K] {σ : Type*} [DecidableEq σ]

theorem hasOrderAtLeast_zero (N : ℕ) : HasOrderAtLeast N (0 : MvPowerSeries σ K) := fun e _ => by simp

theorem hasOrderAtLeast_sum {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries σ K) {N : ℕ}
    (h : ∀ i ∈ s, HasOrderAtLeast N (f i)) : HasOrderAtLeast N (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasOrderAtLeast_zero N
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hasOrderAtLeast_add (h a (by simp)) (ih (fun i hi => h i (by simp [hi])))

theorem hasOrderAtLeast_pow_sub_pow {x y : MvPowerSeries σ K} (hx : HasOrderAtLeast 1 x) (hy : HasOrderAtLeast 1 y) {d : ℕ}
    (hxy : HasOrderAtLeast (d + 1) (x - y)) (N : ℕ) : HasOrderAtLeast (d + N) (x ^ N - y ^ N) := by
  rcases N with _ | M
  · simpa using hasOrderAtLeast_zero (σ := σ) (K := K) d
  rw [← geom_sum₂_mul]
  have hs : HasOrderAtLeast M (∑ i ∈ Finset.range (M + 1), x ^ i * y ^ (M + 1 - 1 - i)) := by
    refine hasOrderAtLeast_sum _ _ (fun i hi => ?_)
    have hi' := Finset.mem_range.1 hi
    have hm := hasOrderAtLeast_mul (hasOrderAtLeast_pow hx i) (hasOrderAtLeast_pow hy (M + 1 - 1 - i))
    exact hasOrderAtLeast_mono hm (by omega)
  have hm := hasOrderAtLeast_mul hs hxy
  exact hasOrderAtLeast_mono hm (by omega)

theorem hasOrderAtLeast_finsuppProd_pow_sub {τ' : Type*} (a a' : τ' → MvPowerSeries σ K) (ha : ∀ s, HasOrderAtLeast 1 (a s))
    (ha' : ∀ s, HasOrderAtLeast 1 (a' s)) {d : ℕ} (hd : ∀ s, HasOrderAtLeast (d + 1) (a s - a' s)) (D : τ' →₀ ℕ) :
    HasOrderAtLeast (d + D.degree) ((D.prod fun s e => a s ^ e) - (D.prod fun s e => a' s ^ e)) := by
  classical
  rw [finsuppProd_pow_eq_prod_support, finsuppProd_pow_eq_prod_support, Finsupp.degree_apply]
  induction D.support using Finset.induction_on with
  | empty => simpa using hasOrderAtLeast_zero (σ := σ) (K := K) (d + 0)
  | insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.sum_insert hx]
    have hP : HasOrderAtLeast (∑ s ∈ t, D s) (∏ s ∈ t, a s ^ D s) := by
      clear ih hx
      induction t using Finset.induction_on with
      | empty => simpa using hasOrderAtLeast_zero_left (1 : MvPowerSeries σ K)
      | insert y t hy ih2 =>
        rw [Finset.prod_insert hy, Finset.sum_insert hy]
        exact hasOrderAtLeast_mul (hasOrderAtLeast_pow (ha y) _) ih2
    have e1 : (a x ^ D x * ∏ s ∈ t, a s ^ D s) - (a' x ^ D x * ∏ s ∈ t, a' s ^ D s) =
        (a x ^ D x - a' x ^ D x) * ∏ s ∈ t, a s ^ D s +
          a' x ^ D x * ((∏ s ∈ t, a s ^ D s) - ∏ s ∈ t, a' s ^ D s) := by ring
    rw [e1]
    refine hasOrderAtLeast_add ?_ ?_
    · have hm := hasOrderAtLeast_mul (hasOrderAtLeast_pow_sub_pow (ha x) (ha' x) (hd x) (D x)) hP
      exact hasOrderAtLeast_mono hm (by omega)
    · have hm := hasOrderAtLeast_mul (hasOrderAtLeast_pow (ha' x) (D x)) ih
      exact hasOrderAtLeast_mono hm (by omega)

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ} {v : Valuation K ℝ≥0}

theorem degree_some_le (D : Option (Fin n) →₀ ℕ) : D.some.degree ≤ D.degree := by
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fintype.sum_option]; simp

theorem hasOrderAtLeast_higherPartSubst_sub (θ : K →ₐ[k] PowerSeries K) (T : K →ₐ[k] MvPowerSeries (Fin n) K)
    (τ : Fin n → K) {ε ε' : Fin n → MvPowerSeries (Option Unit) K}
    (hε0 : ∀ i, constantCoeff (ε i) = 0) (hε0' : ∀ i, constantCoeff (ε' i) = 0) {d : ℕ}
    (hd : ∀ j, HasOrderAtLeast (d + 1) (ε j - ε' j)) (i : Fin n) :
    HasOrderAtLeast (d + 2) (higherPartSubst θ T τ ε i - higherPartSubst θ T τ ε' i) := by
  intro e he
  have h1 := hasSubst_shiftSubstMap hε0
  have h2 := hasSubst_shiftSubstMap hε0'
  rw [higherPartSubst, higherPartSubst, map_sub, coeff_subst h1, coeff_subst h2,
    ← finsum_sub_distrib (coeff_subst_finite h1 _ e) (coeff_subst_finite h2 _ e)]
  refine finsum_eq_zero_of_forall_eq_zero (fun D => ?_)
  rw [← smul_sub]
  by_cases hD : D.some.degree ≤ 1
  · rw [coeff_higherPart_of_degree_le_one θ T τ i D hD, zero_smul]
  · push Not at hD
    have hdiff := hasOrderAtLeast_finsuppProd_pow_sub (shiftSubstMap ε) (shiftSubstMap ε') (hasOrderAtLeast_one_shiftSubstMap hε0) (hasOrderAtLeast_one_shiftSubstMap hε0') (d := d)
      (fun o => by
        cases o with
        | none => simpa [shiftSubstMap] using hasOrderAtLeast_zero (σ := Option Unit) (K := K) (d + 1)
        | some j => exact hd j) D
    have hz := hdiff e (by have := degree_some_le D; omega)
    rw [map_sub] at hz
    rw [hz, smul_zero]

theorem weightedCoeffBoundedUpToDegree_higherPartSubst (θ : K →ₐ[k] PowerSeries K) (T : K →ₐ[k] MvPowerSeries (Fin n) K)
    {τ : Fin n → K} {c x ρ : ℝ≥0}
    (hTay : ∀ g (I : Fin n →₀ ℕ), v (coeff I (T g)) * ∏ i, v (τ i) ^ I i ≤
      c ^ (2 * I.degree) * v g) (hcx : c ^ 2 * x ≤ 1)
    {ε : Fin n → MvPowerSeries (Option Unit) K} (hε0 : ∀ i, constantCoeff (ε i) = 0) {d : ℕ}
    (hεb : ∀ j, WeightedCoeffBoundedUpToDegree v (fun _ => ρ) (ε j) (x * v (τ j)) d) (i : Fin n)
    (hτb : ∀ m, weightedValue v ρ (θ (τ i)) m ≤ v (τ i)) :
    WeightedCoeffBoundedUpToDegree v (fun _ => ρ) (higherPartSubst θ T τ ε i) ((c ^ 2 * x) ^ 2 * v (τ i)) d :=
  weightedCoeffBoundedUpToDegree_subst (shiftSubstMap ε) (hasSubst_shiftSubstMap hε0) (hasOrderAtLeast_one_shiftSubstMap hε0) (variableWeights ρ x (fun i => v (τ i))) (weightedCoeffBoundedUpToDegree_shiftSubstMap hεb) _ _
    (fun D _ => mvWeightedValue_higherPart_le θ T hTay hcx i hτb D)

end
end Desingularization.LogResolution.AlgClosedValuedFields.NewtonMap
