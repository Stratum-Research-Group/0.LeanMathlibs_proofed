import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.ArcGenerators
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.Arcs

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]
  {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P] {n : ℕ}

theorem term_bound (v : Valuation K ℝ≥0) {Λ : ℝ} (hΛ : 0 ≤ Λ) (τ : Fin n → K)
    (T : K →ₐ[k] MvPowerSeries (Fin n) K) (φ : K →ₐ[k] PowerSeries P) (δ : Fin n → PowerSeries P)
    (c0 : ℝ≥0) (hφb : ∀ h, arcGenerators Λ (φ h) (v h)) (hδb : ∀ i, arcGenerators Λ (δ i) (c0 * v (τ i)))
    (g : K) (d : Fin n →₀ ℕ) :
    arcGenerators Λ (φ (coeff d (T g)) * d.prod fun i e => δ i ^ e)
      (((c0 ^ d.degree * (v (coeff d (T g)) * ∏ i, v (τ i) ^ d i) : ℝ≥0) : ℝ)) := by
  rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  have h1 := isBounded_mul hΛ (by positivity) (Finset.prod_nonneg fun i _ => by positivity)
    (hφb (coeff d (T g)))
    (isBounded_prod hΛ Finset.univ (fun i => δ i ^ d i) (fun i => ((c0 : ℝ) * v (τ i)) ^ d i)
      (fun i => by positivity) (fun i => isBounded_pow hΛ (by positivity) (hδb i) _))
  refine isBounded_mono h1 (le_of_eq ?_)
  rw [Finsupp.degree_eq_sum]
  push_cast
  rw [← Finset.prod_pow_eq_pow_sum]
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib]
  ring

theorem coeff_bound (τ : Fin n → K)
    (hsep : ∀ g : K, IsSeparable (IntermediateField.adjoin k (Set.range τ)) g)
    (T : K →ₐ[k] MvPowerSeries (Fin n) K) (hT0 : ∀ g, constantCoeff (T g) = g)
    (hT1 : ∀ i, T (τ i) = C (τ i) + X i)
    (φ χ : K →ₐ[k] PowerSeries P) (δ : Fin n → PowerSeries P)
    (hδ : ∀ i, PowerSeries.constantCoeff (δ i) = 0)
    (hχ0 : ∀ g, PowerSeries.constantCoeff (χ g) = PowerSeries.constantCoeff (φ g))
    (hχτ : ∀ i, χ (τ i) = φ (τ i) + δ i)
    (v : Valuation K ℝ≥0) {Λ : ℝ} (hΛ : 0 < Λ) (c c0 : ℝ≥0) (hcc : c ^ 2 * c0 ≤ 1)
    (hTb : ∀ g (I : Fin n →₀ ℕ), v (coeff I (T g)) * ∏ i, v (τ i) ^ I i ≤ c ^ (2 * I.degree) * v g)
    (hφb : ∀ h, arcGenerators Λ (φ h) (v h)) (hδb : ∀ i, arcGenerators Λ (δ i) (c0 * v (τ i))) (g : K) (m : ℕ) :
    ‖PowerSeries.coeff m (χ g) - PowerSeries.coeff m (φ g)‖ * Λ ^ m ≤ ((c ^ 2 * c0 * v g : ℝ≥0) : ℝ) := by
  classical
  set t : (Fin n →₀ ℕ) → P := fun d => PowerSeries.coeff m (φ (coeff d (T g)) * d.prod fun i e => δ i ^ e)
    with ht
  have hfin := taylor_finite (fun d => φ (coeff d (T g))) δ hδ m
  rw [taylor_coeff τ hsep T hT0 hT1 φ χ δ hδ hχ0 hχτ g m]
  set s := hfin.toFinset ∪ {0}
  have hsub : Function.support t ⊆ ↑s := by
    intro d hd
    simp only [s, Finset.coe_union, Set.mem_union, Set.Finite.coe_toFinset]
    exact Or.inl hd
  rw [finsum_eq_sum_of_support_subset t hsub]
  have ht0 : t 0 = PowerSeries.coeff m (φ g) := by
    simp [t, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hT0]
  rw [← ht0, ← Finset.sum_erase_eq_sub (by simp [s])]
  have hΛm : 0 < Λ ^ m := pow_pos hΛ m
  rw [← le_div_iff₀ hΛm]
  apply norm_sum_le _ _ (by positivity)
  intro d hd
  have hd0 : d ≠ 0 := Finset.ne_of_mem_erase hd
  rw [le_div_iff₀ hΛm]
  refine (term_bound v hΛ.le τ T φ δ c0 hφb hδb g d m).trans ?_
  have hdeg : d.degree ≠ 0 := by
    intro h0
    exact hd0 ((Finsupp.degree_eq_zero_iff d).1 h0)
  norm_cast
  calc c0 ^ d.degree * (v (coeff d (T g)) * ∏ i, v (τ i) ^ d i)
      ≤ c0 ^ d.degree * (c ^ (2 * d.degree) * v g) :=
        mul_le_mul_of_nonneg_left (hTb g d) (by positivity)
    _ = (c ^ 2 * c0) ^ d.degree * v g := by rw [mul_pow, pow_mul]; ring
    _ ≤ c ^ 2 * c0 * v g :=
        mul_le_mul_of_nonneg_right (pow_le_of_le_one (by positivity) hcc hdeg) (by positivity)

end
end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.Arcs
