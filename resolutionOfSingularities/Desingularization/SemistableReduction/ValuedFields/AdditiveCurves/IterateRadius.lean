import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.JacobianTranscendenceDegree
open scoped NNReal
open PowerSeries Filter Topology

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NewtonIteration

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0} {n : ℕ}

theorem le_iterate_bound (θ : K →ₐ[k] PowerSeries K) {ρ : ℝ≥0} {g : K} (hg : IsNull v ρ (θ g)) (m : ℕ) :
    weight v ρ (θ g) m ≤ generator v θ ρ g := by
  obtain ⟨B, _, hB⟩ := isNull_isBounded hg
  exact le_ciSup (f := fun m => v (coeffMap θ m g) * ρ ^ m) ⟨B, by rintro _ ⟨m, rfl⟩; exact hB m⟩ m

theorem radius_iterate (θ : K →ₐ[k] PowerSeries K) (hc : ∀ g, coeff 0 (θ g) = g)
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
    (hex : ∃ g : K, g ≠ 0 ∧ ¬ IsStrict v ρ (θ g))
    (hτA : ∀ i, τ i ∈ baseAlgebra (v := v) θ A ρ) (hτs : ∀ i, IsStrict v ρ (θ (τ i)))
    (hdet : IsStrict v ρ (jacobianIdeal T θ τ).det)
    (hcx : c ^ 2 * (max (c ^ 2) 1 ^ n * c0') < 1)
    (hx2 : max (c ^ 2) 1 ^ n * (c ^ 2 * (max (c ^ 2) 1 ^ n * c0')) ^ 2 ≤ max (c ^ 2) 1 ^ n * c0')
    (hrb : ∀ i d, boundMonomial v (fun _ => ρ) (phiRingHom θ (τ i) - psiRingHom θ T (fun _ => 0) (τ i))
      (c0' * v (τ i)) d)
    (hdgen : ∀ s ∈ G, ∀ j, totalDegree T j s ∈ baseAlgebra (v := v) θ A ρ)
    (hkah : ∀ s (hs : s ∈ G), differentialForm (T := T) (baseAlgebra (v := v) θ A ρ) hτA
      ⟨s, mem_baseSubring_of_mem (hG ▸ Algebra.subset_adjoin hs)⟩
      (fun j => hdgen s hs j) = 0)
    (S : Finset K) (hS : ∀ s ∈ S, s ∈ baseAlgebra (v := v) θ A ρ ∧ IsStrict v ρ (θ s)) :
    IsAlmostIterativeSubalgebra v θ ρ (baseAlgebra (v := v) θ A ρ) (c ^ 2 * (max (c ^ 2) 1 ^ n * c0')) ∧
      DerivationData v θ ρ (baseAlgebra (v := v) θ A ρ) ∧ ∀ s ∈ S, s ∈ baseAlgebra (v := v) θ A ρ ∧ initialIndex v θ ρ s := by
  set κ := max (c ^ 2) 1 ^ n
  set x := κ * c0'
  have hvτ : ∀ i, 0 < v (τ i) := fun i => pos_iff_ne_zero.2 ((v.ne_zero_iff).2 (hτ0 i))
  have hT1 : ∀ j y, v (totalDegree T j y) * v (τ j) ≤ c ^ 2 * v y := by
    intro j y
    have := hTay y (Finsupp.single j 1)
    simp only [Finsupp.degree_single, mul_one] at this
    have hp : ∏ i, v (τ i) ^ (Finsupp.single j 1 : Fin n →₀ ℕ) i = v (τ j) := by
      rw [Finset.prod_eq_single j]
      · simp
      · intro b _ hb; simp [Finsupp.single_apply, Ne.symm hb]
      · simp
    rw [hp] at this; exact this
  have hch : ∀ j g, polynomialDegree T j (θ g) = ∑ i, θ (totalDegree T i g) * polynomialDegree T j (θ (τ i)) := fun j g =>
    chain_rule hTc hτ hsep θ (fun g => by rw [← coeff_zero_eq_constantCoeff_apply]; exact hc g) j g
  have hτb : ∀ i m, weight v ρ (θ (τ i)) m ≤ v (τ i) := fun i m => by
    have := weight_le_of_isStrict (hτs i) m; rwa [hc] at this
  have hJb : ∀ i j, bound v ρ (jacobianIdeal T θ τ i j) (max (c ^ 2) 1) := by
    intro i j
    refine isBounded_mono (norm_jacobian_le hτ0 hT1 θ (fun i => v (τ i)) hτb i j) ?_
    rw [mul_div_assoc, div_self (hvτ i).ne', mul_one]; exact le_max_left _ _
  have h0det := constantCoeff_det_jacobian θ hc hτ0 hτ
  obtain ⟨Jinv, hJ, hJinv⟩ := exists_jacobian_inv θ (le_max_right _ _) hdet h0det hJb
  have hr0 : ∀ j, MvPowerSeries.constantCoeff (phiRingHom θ (τ j) - psiRingHom θ T (fun _ => 0) (τ j)) = 0 :=
    fun j => by rw [map_sub, constantCoeff_phi θ hc, constantCoeff_psi θ T hc hTc (by simp), sub_self]
  obtain ⟨ε, hε0, hεb, hεeq⟩ := exists_root_of_newton θ T Jinv hτ0 hJ hTay hcx.le hτb hJinv hr0 hrb le_rfl hx2
  have hall := phi_eq_psi θ T hc hTc hsep hε0 hεeq
  have hnull := isNull_baseSubring θ hc A hρΛ' hover
  refine ⟨⟨hρ0, hcx, fun g => hc g, hirr, fun g hg => tendsto_of_isNull (hnull g hg),
    stable_baseSubring θ hc A hstab, isUnit_baseSubring θ hc A, fun g hg l m => ?_, nontrivial_baseSubring θ hc A hfrac hex⟩,
    ⟨essFiniteType_baseSubring θ hc A ρ ⟨G, hG⟩, isFractionRing_baseSubring θ A ρ hfrac, n, fun i => ⟨τ i, hτA i⟩,
      fun j g => ⟨totalDegree T j g, derivation_baseSubring θ hc hTc A ρ G hG hdgen g g.2 j⟩,
      c ^ 2 * κ * ∑ l, (v (τ l))⁻¹, fun g => ?_, fun j g => ?_⟩,
    fun s hs => ⟨(hS s hs).1, (index_eq_zero_iff θ hc s).2 (hS s hs).2⟩⟩
  · exact valuation_coeff_comp_sub_choose_mul_le θ T hTc hTay hcx.le hε0 hεb g (hall g) (le_iterate_bound θ (hnull g hg)) l m
  · have hz := exists_extend_generators (T := T) hTc (baseAlgebra (v := v) θ A ρ) hτA
      (derivation_baseSubring θ hc hTc A ρ G hG hdgen) A (fun a ha => mem_baseSubring_of_mem ha) G hG
      (by
        rintro _ ⟨a, ha, h, hh, hs, rfl⟩
        exact ⟨a, ha, h, hh, ne_of_isStrict hc hs, inv_mem_baseSubring hh hs, div_eq_mul_inv a h⟩)
      hkah g
    exact sub_eq_zero.1 hz
  · have hb := derivativeT_isBounded θ hτ0 hT1 hch hdet hJb (g : K) (generator v θ ρ g) (le_iterate_bound θ (hnull g g.2)) j
    rw [h0det, map_one, inv_one, one_mul] at hb
    show generator v θ ρ (totalDegree T j g) ≤ _
    refine ciSup_le (fun m => (hb m).trans ?_)
    rw [div_eq_mul_inv]
    calc c ^ 2 * generator v θ ρ g * κ * (v (τ j))⁻¹ = c ^ 2 * κ * (v (τ j))⁻¹ * generator v θ ρ g := by ring
      _ ≤ (c ^ 2 * κ * ∑ l, (v (τ l))⁻¹) * generator v θ ρ g := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ zero_le) zero_le
        exact Finset.single_le_sum (f := fun l => (v (τ l))⁻¹) (fun _ _ => by positivity)
          (Finset.mem_univ j)

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0} {n : ℕ}

theorem hasBoundedRadius_of (θ : K →ₐ[k] PowerSeries K) (hc : ∀ g, coeff 0 (θ g) = g)
    (T : K →ₐ[k] MvPowerSeries (Fin n) K) (hTc : ∀ g, MvPowerSeries.constantCoeff (T g) = g)
    {ρ c0' : ℝ≥0} (hc1 : c0' ≤ 1) {a h : K} (ha : IsStrict v ρ (θ a)) (hh : IsStrict v ρ (θ h))
    (hga : ∀ l m, v (coeff m (θ (coeff l (θ a))) - ((m + l).choose l : K) *
      coeff (m + l) (θ a)) * ρ ^ (m + l) ≤ c0' * v a)
    (hgh : ∀ l m, v (coeff m (θ (coeff l (θ h))) - ((m + l).choose l : K) *
      coeff (m + l) (θ h)) * ρ ^ (m + l) ≤ c0' * v h) (d : ℕ) :
    boundMonomial v (fun _ => ρ) (phiRingHom θ (a / h) - psiRingHom θ T (fun _ => 0) (a / h)) (c0' * v (a / h)) d := by
  have hh0 := ne_of_isStrict hc hh
  let Θ : K →+* MvPowerSeries (Option Unit) K := signatureSetRestricted.comp θ.toRingHom
  have hΘ : ∀ g, Θ g = psiRingHom θ T (fun _ => 0) g := fun g => by
    show signatureSetRestricted (θ g) = _; rw [sigmaRingHom_apply, theta_eq_sigma θ T hTc]
  have hΘc : ∀ g, MvPowerSeries.constantCoeff (Θ g) = g := fun g => by
    rw [hΘ]; exact constantCoeff_psi θ T hc hTc (by simp) g
  have hτs := isStrict_quotient θ hc ha hh
  have key := errorTerm_quotient (v := v) (ρ := ρ) (phiRingHom θ) Θ hc1 (τ := a / h) (a := a) (h := h) (div_mul_cancel₀ a hh0) hh0
    (constantCoeff_phi θ hc) hΘc
    (fun d => by
      rw [hΘ, theta_eq_sigma θ T hTc]
      exact isBounded_sigma (fun m => by have := weight_le_of_isStrict hτs m; rwa [hc] at this) d)
    ⟨signatureSet (θ h)⁻¹, by
      rw [hΘ, theta_eq_sigma θ T hTc, ← signatureSet_mul, PowerSeries.mul_inv_cancel, sigma_one]
      rw [← coeff_zero_eq_constantCoeff_apply, hc]; exact hh0,
     fun d => isBounded_sigma (fun m => by
      rcases Nat.eq_zero_or_pos m with hm | hm
      · rw [hm, weight_inv_zero, hc]
      · have := (isStrict_inv hh).2 m hm; rw [weight_inv_zero, hc] at this; exact this.le) d⟩
    (fun d => by rw [hΘ]; exact norm_errorTerm_le_of θ T hTc a hga d)
    (fun d => by rw [hΘ]; exact norm_errorTerm_le_of θ T hTc h hgh d) d
  rwa [hΘ] at key

end
end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NewtonIteration
