import Desingularization.SemistableReduction.ImmediateRadicialExtensions.WeightedCoefficientEstimates
open scoped NNReal
open PowerSeries Filter Topology

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.NewtonMaps

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0} {n : ℕ}

theorem weightedCoeff_le_gaussNorm (θ : K →ₐ[k] PowerSeries K) {ρ : ℝ≥0} {g : K} (hg : WeightedCoeffTendstoZero v ρ (θ g)) (m : ℕ) :
    weightedCoeff v ρ (θ g) m ≤ gaussNorm v θ ρ g := by
  obtain ⟨B, _, hB⟩ := exists_pos_bound_weightedCoeff hg
  exact le_ciSup (f := fun m => v (familyCoeff θ m g) * ρ ^ m) ⟨B, by rintro _ ⟨m, rfl⟩; exact hB m⟩ m

theorem isConvergentStableFamily_strictDenominatorSubalgebra (θ : K →ₐ[k] PowerSeries K) (hc : ∀ g, coeff 0 (θ g) = g)
    (T : K →ₐ[k] MvPowerSeries (Fin n) K) (hTc : ∀ g, MvPowerSeries.constantCoeff (T g) = g)
    {τ : Fin n → K} (hτ0 : ∀ i, τ i ≠ 0)
    (hτ : ∀ i, T (τ i) = MvPowerSeries.C (τ i) + MvPowerSeries.X i)
    (hsep : ∀ g : K, IsSeparable (IntermediateField.adjoin k (Set.range τ)) g) {c : ℝ≥0}
    (hTay : ∀ g (I : Fin n →₀ ℕ), v (MvPowerSeries.coeff I (T g)) * ∏ i, v (τ i) ^ I i ≤
      c ^ (2 * I.degree) * v g)
    (A : Subalgebra k K) (G : Finset K) (hG : Algebra.adjoin k (G : Set K) = A)
    (hfrac : ∀ g : K, ∃ a ∈ A, ∃ h ∈ A, g = a / h) (hstab : ∀ g ∈ A, ∀ m, coeff m (θ g) ∈ A)
    {Λ' : ℝ≥0}
    (hover : ∀ g ∈ A, ∃ C : ℝ≥0, ∀ l m, v (coeff m (θ (coeff l (θ g)))) * Λ' ^ (m + l) ≤ C)
    {ρ c0' : ℝ≥0} (hρΛ' : ρ < Λ') (hρ0 : 0 < ρ)
    (hirr : ∀ (a b : K) (i j : ℕ), a ≠ 0 → v a * ρ ^ i = v b * ρ ^ j → i = j)
    (hex : ∃ g : K, g ≠ 0 ∧ ¬ ConstantCoeffStrictlyDominates v ρ (θ g))
    (hτA : ∀ i, τ i ∈ strictDenominatorSubalgebra (v := v) θ A ρ) (hτs : ∀ i, ConstantCoeffStrictlyDominates v ρ (θ (τ i)))
    (hdet : ConstantCoeffStrictlyDominates v ρ (normalizedJacobian T θ τ).det)
    (hcx : c ^ 2 * (max (c ^ 2) 1 ^ n * c0') < 1)
    (hx2 : max (c ^ 2) 1 ^ n * (c ^ 2 * (max (c ^ 2) 1 ^ n * c0')) ^ 2 ≤ max (c ^ 2) 1 ^ n * c0')
    (hrb : ∀ i d, MvWeightedCoeffBounded v (fun _ => ρ) (doubleExpansionRingHom θ (τ i) - taylorSubst θ T (fun _ => 0) (τ i))
      (c0' * v (τ i)) d)
    (hdgen : ∀ s ∈ G, ∀ j, taylorPartialDeriv T j s ∈ strictDenominatorSubalgebra (v := v) θ A ρ)
    (hkah : ∀ s (hs : s ∈ G), differentialCorrection (T := T) (strictDenominatorSubalgebra (v := v) θ A ρ) hτA
      ⟨s, mem_strictDenominatorSubalgebra_of_mem (hG ▸ Algebra.subset_adjoin hs)⟩
      (fun j => hdgen s hs j) = 0)
    (S : Finset K) (hS : ∀ s ∈ S, s ∈ strictDenominatorSubalgebra (v := v) θ A ρ ∧ ConstantCoeffStrictlyDominates v ρ (θ s)) :
    IsConvergentStableFamily v θ ρ (strictDenominatorSubalgebra (v := v) θ A ρ) (c ^ 2 * (max (c ^ 2) 1 ^ n * c0')) ∧
      HasBoundedDualDerivations v θ ρ (strictDenominatorSubalgebra (v := v) θ A ρ) ∧ ∀ s ∈ S, s ∈ strictDenominatorSubalgebra (v := v) θ A ρ ∧ IsIndexZero v θ ρ s := by
  set κ := max (c ^ 2) 1 ^ n
  set x := κ * c0'
  have hvτ : ∀ i, 0 < v (τ i) := fun i => pos_iff_ne_zero.2 ((v.ne_zero_iff).2 (hτ0 i))
  have hT1 : ∀ j y, v (taylorPartialDeriv T j y) * v (τ j) ≤ c ^ 2 * v y := by
    intro j y
    have := hTay y (Finsupp.single j 1)
    simp only [Finsupp.degree_single, mul_one] at this
    have hp : ∏ i, v (τ i) ^ (Finsupp.single j 1 : Fin n →₀ ℕ) i = v (τ j) := by
      rw [Finset.prod_eq_single j]
      · simp
      · intro b _ hb; simp [Finsupp.single_apply, Ne.symm hb]
      · simp
    rw [hp] at this; exact this
  have hch : ∀ j g, coeffwiseDerivative T j (θ g) = ∑ i, θ (taylorPartialDeriv T i g) * coeffwiseDerivative T j (θ (τ i)) := fun j g =>
    coeffwiseDerivative_algHom_eq_sum hTc hτ hsep θ (fun g => by rw [← coeff_zero_eq_constantCoeff_apply]; exact hc g) j g
  have hτb : ∀ i m, weightedCoeff v ρ (θ (τ i)) m ≤ v (τ i) := fun i m => by
    have := weightedCoeff_le_of_constantCoeffStrictlyDominates (hτs i) m; rwa [hc] at this
  have hJb : ∀ i j, WeightedCoeffBounded v ρ (normalizedJacobian T θ τ i j) (max (c ^ 2) 1) := by
    intro i j
    refine weightedCoeffBounded_mono (weightedCoeffBounded_normalizedJacobian hτ0 hT1 θ (fun i => v (τ i)) hτb i j) ?_
    rw [mul_div_assoc, div_self (hvτ i).ne', mul_one]; exact le_max_left _ _
  have h0det := coeff_zero_det_normalizedJacobian θ hc hτ0 hτ
  obtain ⟨Jinv, hJ, hJinv⟩ := exists_inverse_normalizedJacobian_weightedCoeff_le θ (le_max_right _ _) hdet h0det hJb
  have hr0 : ∀ j, MvPowerSeries.constantCoeff (doubleExpansionRingHom θ (τ j) - taylorSubst θ T (fun _ => 0) (τ j)) = 0 :=
    fun j => by rw [map_sub, constantCoeff_doubleExpansionRingHom θ hc, constantCoeff_taylorSubst θ T hc hTc (by simp), sub_self]
  obtain ⟨ε, hε0, hεb, hεeq⟩ := exists_doubleExpansionRingHom_eq_taylorSubst θ T Jinv hτ0 hJ hTay hcx.le hτb hJinv hr0 hrb le_rfl hx2
  have hall := doubleExpansionRingHom_eq_taylorSubst_of_eq_on_range θ T hc hTc hsep hε0 hεeq
  have hnull := weightedCoeffTendstoZero_of_mem_strictDenominatorSubalgebra θ hc A hρΛ' hover
  refine ⟨⟨hρ0, hcx, fun g => hc g, hirr, fun g hg => tendsto_valuation_coeff_mul_pow (hnull g hg),
    coeff_mem_strictDenominatorSubalgebra θ hc A hstab, inv_mem_strictDenominatorSubalgebra_of_isIndexZero θ hc A, fun g hg l m => ?_, exists_mem_strictDenominatorSubalgebra_not_isIndexZero θ hc A hfrac hex⟩,
    ⟨essFiniteType_strictDenominatorSubalgebra θ hc A ρ ⟨G, hG⟩, exists_eq_div_strictDenominatorSubalgebra θ A ρ hfrac, n, fun i => ⟨τ i, hτA i⟩,
      fun j g => ⟨taylorPartialDeriv T j g, taylorPartialDeriv_mem_strictDenominatorSubalgebra θ hc hTc A ρ G hG hdgen g g.2 j⟩,
      c ^ 2 * κ * ∑ l, (v (τ l))⁻¹, fun g => ?_, fun j g => ?_⟩,
    fun s hs => ⟨(hS s hs).1, (isIndexZero_iff θ hc s).2 (hS s hs).2⟩⟩
  · exact coeff_iterate_sub_choose_mul_le_of_eq_taylorSubst θ T hTc hTay hcx.le hε0 hεb g (hall g) (weightedCoeff_le_gaussNorm θ (hnull g hg)) l m
  · have hz := differentialCorrection_eq_zero_of_generators (T := T) hTc (strictDenominatorSubalgebra (v := v) θ A ρ) hτA
      (taylorPartialDeriv_mem_strictDenominatorSubalgebra θ hc hTc A ρ G hG hdgen) A (fun a ha => mem_strictDenominatorSubalgebra_of_mem ha) G hG
      (by
        rintro _ ⟨a, ha, h, hh, hs, rfl⟩
        exact ⟨a, ha, h, hh, ne_zero_of_constantCoeffStrictlyDominates hc hs, inv_mem_strictDenominatorSubalgebra hh hs, div_eq_mul_inv a h⟩)
      hkah g
    exact sub_eq_zero.1 hz
  · have hb := weightedCoeffBounded_taylorPartialDeriv θ hτ0 hT1 hch hdet hJb (g : K) (gaussNorm v θ ρ g) (weightedCoeff_le_gaussNorm θ (hnull g g.2)) j
    rw [h0det, map_one, inv_one, one_mul] at hb
    show gaussNorm v θ ρ (taylorPartialDeriv T j g) ≤ _
    refine ciSup_le (fun m => (hb m).trans ?_)
    rw [div_eq_mul_inv]
    calc c ^ 2 * gaussNorm v θ ρ g * κ * (v (τ j))⁻¹ = c ^ 2 * κ * (v (τ j))⁻¹ * gaussNorm v θ ρ g := by ring
      _ ≤ (c ^ 2 * κ * ∑ l, (v (τ l))⁻¹) * gaussNorm v θ ρ g := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ zero_le) zero_le
        exact Finset.single_le_sum (f := fun l => (v (τ l))⁻¹) (fun _ _ => by positivity)
          (Finset.mem_univ j)

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0} {n : ℕ}

theorem mvWeightedCoeffBounded_doubleExpansion_sub_taylorSubst_div (θ : K →ₐ[k] PowerSeries K) (hc : ∀ g, coeff 0 (θ g) = g)
    (T : K →ₐ[k] MvPowerSeries (Fin n) K) (hTc : ∀ g, MvPowerSeries.constantCoeff (T g) = g)
    {ρ c0' : ℝ≥0} (hc1 : c0' ≤ 1) {a h : K} (ha : ConstantCoeffStrictlyDominates v ρ (θ a)) (hh : ConstantCoeffStrictlyDominates v ρ (θ h))
    (hga : ∀ l m, v (coeff m (θ (coeff l (θ a))) - ((m + l).choose l : K) *
      coeff (m + l) (θ a)) * ρ ^ (m + l) ≤ c0' * v a)
    (hgh : ∀ l m, v (coeff m (θ (coeff l (θ h))) - ((m + l).choose l : K) *
      coeff (m + l) (θ h)) * ρ ^ (m + l) ≤ c0' * v h) (d : ℕ) :
    MvWeightedCoeffBounded v (fun _ => ρ) (doubleExpansionRingHom θ (a / h) - taylorSubst θ T (fun _ => 0) (a / h)) (c0' * v (a / h)) d := by
  have hh0 := ne_zero_of_constantCoeffStrictlyDominates hc hh
  let Θ : K →+* MvPowerSeries (Option Unit) K := substSumRingHom.comp θ.toRingHom
  have hΘ : ∀ g, Θ g = taylorSubst θ T (fun _ => 0) g := fun g => by
    show substSumRingHom (θ g) = _; rw [substSumRingHom_apply, taylorSubst_zero_eq_substSum θ T hTc]
  have hΘc : ∀ g, MvPowerSeries.constantCoeff (Θ g) = g := fun g => by
    rw [hΘ]; exact constantCoeff_taylorSubst θ T hc hTc (by simp) g
  have hτs := constantCoeffStrictlyDominates_div θ hc ha hh
  have key := mvWeightedCoeffBounded_sub_of_mul_eq (v := v) (ρ := ρ) (doubleExpansionRingHom θ) Θ hc1 (τ := a / h) (a := a) (h := h) (div_mul_cancel₀ a hh0) hh0
    (constantCoeff_doubleExpansionRingHom θ hc) hΘc
    (fun d => by
      rw [hΘ, taylorSubst_zero_eq_substSum θ T hTc]
      exact mvWeightedCoeffBounded_substSum (fun m => by have := weightedCoeff_le_of_constantCoeffStrictlyDominates hτs m; rwa [hc] at this) d)
    ⟨substSum (θ h)⁻¹, by
      rw [hΘ, taylorSubst_zero_eq_substSum θ T hTc, ← substSum_mul, PowerSeries.mul_inv_cancel, substSum_one]
      rw [← coeff_zero_eq_constantCoeff_apply, hc]; exact hh0,
     fun d => mvWeightedCoeffBounded_substSum (fun m => by
      rcases Nat.eq_zero_or_pos m with hm | hm
      · rw [hm, weightedCoeff_inv_zero, hc]
      · have := (constantCoeffStrictlyDominates_inv hh).2 m hm; rw [weightedCoeff_inv_zero, hc] at this; exact this.le) d⟩
    (fun d => by rw [hΘ]; exact mvWeightedCoeffBounded_doubleExpansion_sub_taylorSubst_zero θ T hTc a hga d)
    (fun d => by rw [hΘ]; exact mvWeightedCoeffBounded_doubleExpansion_sub_taylorSubst_zero θ T hTc h hgh d) d
  rwa [hΘ] at key

end
end Desingularization.SemistableReduction.AlgClosedValuedFields.NewtonMaps
