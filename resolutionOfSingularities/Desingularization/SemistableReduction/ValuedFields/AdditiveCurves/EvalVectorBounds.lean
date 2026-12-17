import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.WeightCone
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NewtonIteration

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ} {v : Valuation K ℝ≥0}

theorem weightFunction_const {σ : Type*} (ρ : ℝ≥0) (e : σ →₀ ℕ) : weightFunction (fun _ => ρ) e = ρ ^ e.degree := by
  rw [weightFunction, Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]

theorem degree_eq_two (e : Option Unit →₀ ℕ) : e.degree = e none + e (some ()) := by
  rw [Finsupp.degree_eq_sum, Fintype.sum_option]; simp

theorem isMonomialBounded_shift (ρ : ℝ≥0) (d : ℕ) : boundMonomial v (fun _ => ρ) (valuationSupport : MvPowerSeries (Option Unit) K) ρ d := by
  intro e _
  rw [monomialWeight, weightFunction_const, degree_eq_two, show (valuationSupport : MvPowerSeries (Option Unit) K) = valuationSupport ^ 1 by rw [pow_one],
    coeff_shift_pow]
  split_ifs with h
  · rw [h, pow_one]
    refine mul_le_of_le_one_left zero_le ?_
    rcases Nat.lt_or_ge (e none) 2 with h2 | h2
    · interval_cases (e none) <;> simp
    · omega
  · simp

theorem isMonomialBounded_evalVector {ρ x : ℝ≥0} {τv : Fin n → ℝ≥0} {ε : Fin n → MvPowerSeries (Option Unit) K} {d : ℕ}
    (hε : ∀ i, boundMonomial v (fun _ => ρ) (ε i) (x * τv i) d) (o : Option (Fin n)) :
    boundMonomial v (fun _ => ρ) (exceptionalCoefficient ε o) (weightCone ρ x τv o) d := by
  cases o with
  | none => exact isMonomialBounded_shift ρ d
  | some i => exact hε i

theorem order_evalVector {ε : Fin n → MvPowerSeries (Option Unit) K} (hε0 : ∀ i, constantCoeff (ε i) = 0)
    (o : Option (Fin n)) : order 1 (exceptionalCoefficient ε o) := by
  intro e' he'
  have : e' = 0 := (Finsupp.degree_eq_zero_iff e').1 (by omega)
  subst this
  cases o <;> simp [exceptionalCoefficient, valuationSupport, hε0]

theorem valuation_coeff_comp_sub_choose_mul_le (θ : K →ₐ[k] PowerSeries K) (T : K →ₐ[k] MvPowerSeries (Fin n) K)
    (hTc : ∀ x, constantCoeff (T x) = x) {τ : Fin n → K} {c x ρ B : ℝ≥0}
    (hTay : ∀ g (I : Fin n →₀ ℕ), v (coeff I (T g)) * ∏ i, v (τ i) ^ I i ≤
      c ^ (2 * I.degree) * v g) (hcx : c ^ 2 * x ≤ 1)
    {ε : Fin n → MvPowerSeries (Option Unit) K} (hε0 : ∀ i, constantCoeff (ε i) = 0)
    (hεb : ∀ i d, boundMonomial v (fun _ => ρ) (ε i) (x * v (τ i)) d)
    (g : K) (hΦ : phiRingHom θ g = psiRingHom θ T ε g) (hg : ∀ m, weight v ρ (θ g) m ≤ B) (l m : ℕ) :
    v (PowerSeries.coeff m (θ (PowerSeries.coeff l (θ g))) - ((m + l).choose l : K) *
      PowerSeries.coeff (m + l) (θ g)) * ρ ^ (m + l) ≤ c ^ 2 * x * B := by
  classical
  set e : Option Unit →₀ ℕ := Finsupp.single none l + Finsupp.single (some ()) m
  have he1 : e none = l := by simp [e]
  have he2 : e (some ()) = m := by simp [e]
  have hdiff : phiRingHom θ g - psiRingHom θ T (fun _ => 0) g = subst (exceptionalCoefficient ε) (cut (unitRingHom θ T g)) := by
    rw [hΦ, psiRingHom, psiRingHom, subst_sub_cut hε0]
  have hbd := isMonomialBounded_subst (exceptionalCoefficient ε) (hasSubst_evalVector hε0) (order_evalVector hε0)
    (weightCone ρ x (fun i => v (τ i))) (d := e.degree) (isMonomialBounded_evalVector (fun i => hεb i _)) _ _
    (fun D _ => weight_cut_le θ T hTay hcx g hg D)
  rw [← hdiff] at hbd
  have := hbd e le_rfl
  rw [monomialWeight, weightFunction_const, degree_eq_two, map_sub, coeff_phi, coeff_theta θ T hTc, he1, he2] at this
  rw [add_comm m l]; exact this

end
end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NewtonIteration
