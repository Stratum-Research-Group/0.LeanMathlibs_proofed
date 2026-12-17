import Desingularization.SemistableReduction.ImmediateRadicialExtensions.DoubleExpansion
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.NewtonMaps

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ} {v : Valuation K ℝ≥0}

theorem monomialWeight_const {σ : Type*} (ρ : ℝ≥0) (e : σ →₀ ℕ) : monomialWeight (fun _ => ρ) e = ρ ^ e.degree := by
  rw [monomialWeight, Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]

theorem degree_eq_apply_none_add_apply_some (e : Option Unit →₀ ℕ) : e.degree = e none + e (some ()) := by
  rw [Finsupp.degree_eq_sum, Fintype.sum_option]; simp

theorem mvWeightedCoeffBounded_sumVariables (ρ : ℝ≥0) (d : ℕ) : MvWeightedCoeffBounded v (fun _ => ρ) (sumVariables : MvPowerSeries (Option Unit) K) ρ d := by
  intro e _
  rw [mvWeightedCoeff, monomialWeight_const, degree_eq_apply_none_add_apply_some, show (sumVariables : MvPowerSeries (Option Unit) K) = sumVariables ^ 1 by rw [pow_one],
    coeff_sumVariables_pow]
  split_ifs with h
  · rw [h, pow_one]
    refine mul_le_of_le_one_left zero_le ?_
    rcases Nat.lt_or_ge (e none) 2 with h2 | h2
    · interval_cases (e none) <;> simp
    · omega
  · simp

theorem mvWeightedCoeffBounded_substSumAndPerturbation {ρ x : ℝ≥0} {τv : Fin n → ℝ≥0} {ε : Fin n → MvPowerSeries (Option Unit) K} {d : ℕ}
    (hε : ∀ i, MvWeightedCoeffBounded v (fun _ => ρ) (ε i) (x * τv i) d) (o : Option (Fin n)) :
    MvWeightedCoeffBounded v (fun _ => ρ) (substSumAndPerturbation ε o) (variableWeights ρ x τv o) d := by
  cases o with
  | none => exact mvWeightedCoeffBounded_sumVariables ρ d
  | some i => exact hε i

theorem hasOrderGE_one_substSumAndPerturbation {ε : Fin n → MvPowerSeries (Option Unit) K} (hε0 : ∀ i, constantCoeff (ε i) = 0)
    (o : Option (Fin n)) : HasOrderGE 1 (substSumAndPerturbation ε o) := by
  intro e' he'
  have : e' = 0 := (Finsupp.degree_eq_zero_iff e').1 (by omega)
  subst this
  cases o <;> simp [substSumAndPerturbation, sumVariables, hε0]

theorem coeff_iterate_sub_choose_mul_le_of_eq_taylorSubst (θ : K →ₐ[k] PowerSeries K) (T : K →ₐ[k] MvPowerSeries (Fin n) K)
    (hTc : ∀ x, constantCoeff (T x) = x) {τ : Fin n → K} {c x ρ B : ℝ≥0}
    (hTay : ∀ g (I : Fin n →₀ ℕ), v (coeff I (T g)) * ∏ i, v (τ i) ^ I i ≤
      c ^ (2 * I.degree) * v g) (hcx : c ^ 2 * x ≤ 1)
    {ε : Fin n → MvPowerSeries (Option Unit) K} (hε0 : ∀ i, constantCoeff (ε i) = 0)
    (hεb : ∀ i d, MvWeightedCoeffBounded v (fun _ => ρ) (ε i) (x * v (τ i)) d)
    (g : K) (hΦ : doubleExpansionRingHom θ g = taylorSubst θ T ε g) (hg : ∀ m, weightedCoeff v ρ (θ g) m ≤ B) (l m : ℕ) :
    v (PowerSeries.coeff m (θ (PowerSeries.coeff l (θ g))) - ((m + l).choose l : K) *
      PowerSeries.coeff (m + l) (θ g)) * ρ ^ (m + l) ≤ c ^ 2 * x * B := by
  classical
  set e : Option Unit →₀ ℕ := Finsupp.single none l + Finsupp.single (some ()) m
  have he1 : e none = l := by simp [e]
  have he2 : e (some ()) = m := by simp [e]
  have hdiff : doubleExpansionRingHom θ g - taylorSubst θ T (fun _ => 0) g = subst (substSumAndPerturbation ε) (nonconstantInXPart (taylorExpansionRingHom θ T g)) := by
    rw [hΦ, taylorSubst, taylorSubst, subst_sub_subst_zero_eq_subst_nonconstantInXPart hε0]
  have hbd := mvWeightedCoeffBounded_subst (substSumAndPerturbation ε) (hasSubst_substSumAndPerturbation hε0) (hasOrderGE_one_substSumAndPerturbation hε0)
    (variableWeights ρ x (fun i => v (τ i))) (d := e.degree) (mvWeightedCoeffBounded_substSumAndPerturbation (fun i => hεb i _)) _ _
    (fun D _ => mvWeightedCoeff_nonconstantInXPart_taylorExpansion_le θ T hTay hcx g hg D)
  rw [← hdiff] at hbd
  have := hbd e le_rfl
  rw [mvWeightedCoeff, monomialWeight_const, degree_eq_apply_none_add_apply_some, map_sub, coeff_doubleExpansionRingHom, coeff_taylorSubst_zero_eq_choose_mul θ T hTc, he1, he2] at this
  rw [add_comm m l]; exact this

end
end Desingularization.SemistableReduction.AlgClosedValuedFields.NewtonMaps
