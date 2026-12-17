import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.Homogenization
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NewtonIteration

section
variable {K : Type u} [Field K] {σ : Type*} [DecidableEq σ]

theorem order_zero_eq_top (N : ℕ) : order N (0 : MvPowerSeries σ K) := fun e _ => by simp

theorem order_sum {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries σ K) {N : ℕ}
    (h : ∀ i ∈ s, order N (f i)) : order N (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using order_zero_eq_top N
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact order_add (h a (by simp)) (ih (fun i hi => h i (by simp [hi])))

theorem order_pow_sub {x y : MvPowerSeries σ K} (hx : order 1 x) (hy : order 1 y) {d : ℕ}
    (hxy : order (d + 1) (x - y)) (N : ℕ) : order (d + N) (x ^ N - y ^ N) := by
  rcases N with _ | M
  · simpa using order_zero_eq_top (σ := σ) (K := K) d
  rw [← geom_sum₂_mul]
  have hs : order M (∑ i ∈ Finset.range (M + 1), x ^ i * y ^ (M + 1 - 1 - i)) := by
    refine order_sum _ _ (fun i hi => ?_)
    have hi' := Finset.mem_range.1 hi
    have := order_mul (order_pow hx i) (order_pow hy (M + 1 - 1 - i))
    exact order_mono this (by omega)
  have := order_mul hs hxy
  exact order_mono this (by omega)

theorem order_monomial_pow_sub {τ' : Type*} (a a' : τ' → MvPowerSeries σ K) (ha : ∀ s, order 1 (a s))
    (ha' : ∀ s, order 1 (a' s)) {d : ℕ} (hd : ∀ s, order (d + 1) (a s - a' s)) (D : τ' →₀ ℕ) :
    order (d + D.degree) ((D.prod fun s e => a s ^ e) - (D.prod fun s e => a' s ^ e)) := by
  classical
  rw [monomialPow_eq, monomialPow_eq, Finsupp.degree_apply]
  induction D.support using Finset.induction_on with
  | empty => simpa using order_zero_eq_top (σ := σ) (K := K) (d + 0)
  | insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.sum_insert hx]
    have hP : order (∑ s ∈ t, D s) (∏ s ∈ t, a s ^ D s) := by
      clear ih hx
      induction t using Finset.induction_on with
      | empty => simpa using order_zero_le (1 : MvPowerSeries σ K)
      | insert y t hy ih2 =>
        rw [Finset.prod_insert hy, Finset.sum_insert hy]
        exact order_mul (order_pow (ha y) _) ih2
    have e1 : (a x ^ D x * ∏ s ∈ t, a s ^ D s) - (a' x ^ D x * ∏ s ∈ t, a' s ^ D s) =
        (a x ^ D x - a' x ^ D x) * ∏ s ∈ t, a s ^ D s +
          a' x ^ D x * ((∏ s ∈ t, a s ^ D s) - ∏ s ∈ t, a' s ^ D s) := by ring
    rw [e1]
    refine order_add ?_ ?_
    · have := order_mul (order_pow_sub (ha x) (ha' x) (hd x) (D x)) hP
      exact order_mono this (by omega)
    · have := order_mul (order_pow (ha' x) (D x)) ih
      exact order_mono this (by omega)

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ} {v : Valuation K ℝ≥0}

theorem degree_some_le (D : Option (Fin n) →₀ ℕ) : D.some.degree ≤ D.degree := by
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fintype.sum_option]; simp

theorem order_correctionTerm_sub (θ : K →ₐ[k] PowerSeries K) (T : K →ₐ[k] MvPowerSeries (Fin n) K)
    (τ : Fin n → K) {ε ε' : Fin n → MvPowerSeries (Option Unit) K}
    (hε0 : ∀ i, constantCoeff (ε i) = 0) (hε0' : ∀ i, constantCoeff (ε' i) = 0) {d : ℕ}
    (hd : ∀ j, order (d + 1) (ε j - ε' j)) (i : Fin n) :
    order (d + 2) (homogenization θ T τ ε i - homogenization θ T τ ε' i) := by
  intro e he
  have h1 := hasSubst_evalVector hε0
  have h2 := hasSubst_evalVector hε0'
  rw [homogenization, homogenization, map_sub, coeff_subst h1, coeff_subst h2,
    ← finsum_sub_distrib (coeff_subst_finite h1 _ e) (coeff_subst_finite h2 _ e)]
  refine finsum_eq_zero_of_forall_eq_zero (fun D => ?_)
  rw [← smul_sub]
  by_cases hD : D.some.degree ≤ 1
  · rw [coeff_quotientPoly_of_lt θ T τ i D hD, zero_smul]
  · push Not at hD
    have hdiff := order_monomial_pow_sub (exceptionalCoefficient ε) (exceptionalCoefficient ε') (order_evalVector hε0) (order_evalVector hε0') (d := d)
      (fun o => by
        cases o with
        | none => simpa [exceptionalCoefficient] using order_zero_eq_top (σ := Option Unit) (K := K) (d + 1)
        | some j => exact hd j) D
    have := hdiff e (by have := degree_some_le D; omega)
    rw [map_sub] at this
    rw [this, smul_zero]

theorem norm_correctionTerm_le (θ : K →ₐ[k] PowerSeries K) (T : K →ₐ[k] MvPowerSeries (Fin n) K)
    {τ : Fin n → K} {c x ρ : ℝ≥0}
    (hTay : ∀ g (I : Fin n →₀ ℕ), v (coeff I (T g)) * ∏ i, v (τ i) ^ I i ≤
      c ^ (2 * I.degree) * v g) (hcx : c ^ 2 * x ≤ 1)
    {ε : Fin n → MvPowerSeries (Option Unit) K} (hε0 : ∀ i, constantCoeff (ε i) = 0) {d : ℕ}
    (hεb : ∀ j, boundMonomial v (fun _ => ρ) (ε j) (x * v (τ j)) d) (i : Fin n)
    (hτb : ∀ m, weight v ρ (θ (τ i)) m ≤ v (τ i)) :
    boundMonomial v (fun _ => ρ) (homogenization θ T τ ε i) ((c ^ 2 * x) ^ 2 * v (τ i)) d :=
  isMonomialBounded_subst (exceptionalCoefficient ε) (hasSubst_evalVector hε0) (order_evalVector hε0) (weightCone ρ x (fun i => v (τ i))) (isMonomialBounded_evalVector hεb) _ _
    (fun D _ => weight_quotientPoly_le θ T hTay hcx i hτb D)

end
end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NewtonIteration
