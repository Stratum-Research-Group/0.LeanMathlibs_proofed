import Foliation.AllRanks.Local.TowerCharts.CoordinateQuotientCondition

universe u

namespace Foliation.AllRanks.Local.TowerCharts

open Statement.RationalCharts IsLocalRing

section Chart

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E} {n ρ : ℕ} {C : RationalChart D}

theorem mem_R_of_pow_chartRootOrder_eq_one (hCh : C.IsChart) (hA : C.MonomialCondition) (hS4 : C.ContainsRootsOfUnity) {ζ : E} (h : ζ ^ C.chartRootOrder = 1) : ζ ∈ C.R := by
  obtain ⟨-, ζ₀, hζ₀, hprim⟩ := hS4
  haveI : NeZero C.chartRootOrder := ⟨(chartRootOrder_pos hA).ne'⟩
  obtain ⟨i, -, hi⟩ := hprim.eq_pow_of_pow_eq_one h
  rw [← hi]
  exact hCh.isHenselizationAtOrigin.1 _ (pow_mem hζ₀ i)

theorem mem_S_of_pow_chartRootOrder_eq_one (hCh : C.IsChart) (hA : C.MonomialCondition) (hS4 : C.ContainsRootsOfUnity) {ζ : E} (h : ζ ^ C.chartRootOrder = 1) : ζ ∈ C.S :=
  ⟨mem_R_of_pow_chartRootOrder_eq_one hCh hA hS4 h, mem_Ktil_of_pow_chartRootOrder_eq_one h⟩

theorem ne_zero_of_pow_chartRootOrder_eq_one (hA : C.MonomialCondition) {ζ : E} (h : ζ ^ C.chartRootOrder = 1) : ζ ≠ 0 := by
  rintro rfl; rw [zero_pow (chartRootOrder_pos hA).ne'] at h; exact zero_ne_one h

theorem inv_pow_chartRootOrder_eq_one (hA : C.MonomialCondition) {ζ : E} (h : ζ ^ C.chartRootOrder = 1) : ζ⁻¹ ^ C.chartRootOrder = 1 := by rw [inv_pow, h, inv_one]

theorem algEquiv_mem_Ktil (hV : D.IsValidWithoutGoodOrDensity n ρ) (hA : C.MonomialCondition) (hB : C.CoordinateCondition) (hS4 : C.ContainsRootsOfUnity)
    (σ : E ≃ₐ[D.K] E) {z : E} (hz : z ∈ C.chartGaloisExtension) : σ z ∈ C.chartGaloisExtension := by
  have := hV.isAlgClosed
  have := hV.isAlgebraic
  have : IsAlgClosure D.K E := ⟨hV.isAlgClosed, hV.isAlgebraic⟩
  have hN := ktil_normal hV hA hB hS4
  exact (IntermediateField.normal_iff_forall_map_le.1 hN (σ : E →ₐ[D.K] E)) ⟨z, hz, rfl⟩

theorem a_mem_roots_P (hB : C.CoordinateCondition) (p : Fin C.c) (ha : C.center p ≠ 0) :
    C.center p ∈ ((C.centerPoly p).map (algebraMap _ E)).roots := by
  obtain ⟨q, -, hq⟩ := a_mem_rootSet hB p ha
  obtain ⟨-, -, hrest⟩ := hB p
  rcases hrest with h | ⟨-, -, -, hirr, hroot, -⟩
  · exact absurd h ha
  have hP0 : (C.centerPoly p).map (algebraMap _ E) ≠ 0 :=
    (Polynomial.map_ne_zero_iff Subtype.val_injective).2 hirr.ne_zero
  rw [Polynomial.mem_roots hP0, Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def]
  exact hroot

theorem algEquiv_mem_roots_P (hB : C.CoordinateCondition) (σ : E ≃ₐ[D.K] E) (p : Fin C.c) (ha : C.center p ≠ 0) {z : E}
    (hz : z ∈ ((C.centerPoly p).map (algebraMap _ E)).roots) : σ z ∈ ((C.centerPoly p).map (algebraMap _ E)).roots := by
  obtain ⟨Q, hQ, hQe⟩ := exists_polynomial_K_map_eq_P hB p ha
  rw [← hQe] at hz ⊢
  have hQ' : Q.map (algebraMap D.K E) ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap D.K E).injective).2 hQ
  rw [Polynomial.mem_roots hQ'] at hz ⊢
  rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap] at hz ⊢
  have := Polynomial.aeval_algHom_apply (σ : E →ₐ[D.K] E) z Q
  rw [hz, map_zero] at this
  exact this

theorem exists_S_unit_mul_of_isUnitMulMonomial_of_mem_Ktil (hA : C.MonomialCondition) {z : E} (hzK : z ∈ C.chartGaloisExtension) (hU : C.IsUnitMulMonomial z) :
    ∃ (u : E) (e : Fin C.r → ℕ), u ∈ C.S ∧ u ≠ 0 ∧ u⁻¹ ∈ C.S ∧ z = u * ∏ i, C.xPrimeE i ^ e i := by
  obtain ⟨w, hw, b, hzb⟩ := hU
  have hxm0 : C.monomial b ≠ 0 := by rw [monomial_eq_laurentMonomial]; exact laurentMonomial_ne_zero hA _
  have hwK : (w : E) ∈ C.chartGaloisExtension := by
    have : (w : E) = z / C.monomial b := by rw [hzb, mul_div_cancel_right₀ _ hxm0]
    rw [this]; exact C.chartGaloisExtension.div_mem hzK (monomial_mem_Ktil b)
  have hwS : (w : E) ∈ C.S := ⟨w.2, hwK⟩
  exact ⟨w, b, hwS, fun h0 => hw.ne_zero (Subtype.ext h0), inv_mem_S_of_isUnit_R hwS hw, hzb⟩

def AutImageInSOrInverse (C : RationalChart D) (σ : E ≃ₐ[D.K] E) (c α : E) : Prop :=
  σ c ∈ C.S ∨ (σ c ≠ 0 ∧ (σ c)⁻¹ ∈ C.S ∧
    ∃ (u : E) (e : Fin C.r → ℕ), u ∈ C.S ∧ u ≠ 0 ∧ u⁻¹ ∈ C.S ∧ σ α = u * ∏ i, C.xPrimeE i ^ e i)

theorem autImageInSOrInverse_tt [CharZero k] (hV : D.IsValidWithoutGoodOrDensity n ρ) (hR : C.IsOfRationalType) (σ : E ≃ₐ[D.K] E) (j : Fin C.d)
    (α : E) : AutImageInSOrInverse C σ (C.transcendenceBasis j) α := by
  left
  have : σ (C.transcendenceBasis j) = C.transcendenceBasis j := σ.commutes ⟨C.transcendenceBasis j, tt_mem_K hV hR j⟩
  rw [this]; exact ⟨tt_mem_R hR.1 j, tt_mem_Ktil hV hR j⟩

theorem autImageInSOrInverse_xPrimeE (hR : C.IsOfRationalType) (σ : E ≃ₐ[D.K] E) (i : Fin C.r) (α : E) : AutImageInSOrInverse C σ (C.xPrimeE i) α := by
  obtain ⟨hCh, hA, -, -, hS4⟩ := hR
  left
  obtain ⟨ζ, hζ, e⟩ := algHom_xPrimeE_eq_root_mul (σ : E →ₐ[D.K] E) hA i
  have e' : σ (C.xPrimeE i) = ζ * C.xPrimeE i := e
  rw [e']; exact C.S.mul_mem (mem_S_of_pow_chartRootOrder_eq_one hCh hA hS4 hζ) ⟨(C.monomialParam i).2, xPrimeE_mem_Ktil i⟩

theorem autImageInSOrInverse_sigmaE (hV : D.IsValidWithoutGoodOrDensity n ρ) (hR : C.IsOfRationalType) (σ : E ≃ₐ[D.K] E) (i : Fin D.numBoundary) (α : E) :
    AutImageInSOrInverse C σ (C.sigmaE i) α := by
  obtain ⟨hCh, hA, -, -, hS4⟩ := hR
  left
  obtain ⟨ζ, hζ, e⟩ := algHom_sigmaE_eq_root_mul (σ : E →ₐ[D.K] E) hV hA hS4 i
  have e' : σ (C.sigmaE i) = ζ * C.sigmaE i := e
  rw [e']; exact C.S.mul_mem (mem_S_of_pow_chartRootOrder_eq_one hCh hA hS4 hζ) ⟨(C.boundaryParam i).2, sigmaE_mem_Ktil hA i⟩

theorem autImageInSOrInverse_uE [CharZero k] (hV : D.IsValidWithoutGoodOrDensity n ρ) (hR : C.IsOfRationalType) (σ : E ≃ₐ[D.K] E) (p : Fin C.c)
    {α s : E} (h3 : IsIntegralDivUnitMonomial C (C.uE p) α s) : AutImageInSOrInverse C σ (C.uE p) α := by
  have hR' := hR
  obtain ⟨hCh, hA, hB, -, hS4⟩ := hR'
  haveI := isLocalRing_R hCh.isHenselizationAtOrigin
  obtain ⟨ζ, hζ, e0, e1⟩ := algHom_uE_eq (σ : E →ₐ[D.K] E) hV hA hB hS4 p
  have hζ0 := ne_zero_of_pow_chartRootOrder_eq_one hA hζ
  have huS : C.uE p ∈ C.S := ⟨(C.u p).2, uE_mem_Ktil hA hB p⟩
  have hσuK : σ (C.uE p) ∈ C.chartGaloisExtension := algEquiv_mem_Ktil hV hA hB hS4 σ (uE_mem_Ktil hA hB p)
  have hζiS := mem_S_of_pow_chartRootOrder_eq_one hCh hA hS4 (inv_pow_chartRootOrder_eq_one hA hζ)
  by_cases ha : C.center p = 0
  · left
    have e' : σ (C.uE p) = ζ * C.uE p := e0 ha
    rw [e']; exact C.S.mul_mem (mem_S_of_pow_chartRootOrder_eq_one hCh hA hS4 hζ) huS
  have e' : σ (C.uE p) = ζ⁻¹ * (C.uE p + (C.center p - σ (C.center p)) / C.laurentMonomial (C.radiusExponent p)) := e1 ha
  by_cases hσa : σ (C.center p) = C.center p
  · left
    rw [e', hσa, sub_self, zero_div, add_zero]; exact C.S.mul_mem hζiS huS

  obtain ⟨-, -, hrest⟩ := hB p
  rcases hrest with h | ⟨-, -, -, -, -, -, -, hdiff⟩
  · exact absurd h ha
  obtain ⟨hUL, hor⟩ := hdiff _ (a_mem_roots_P hB p ha) _ (algEquiv_mem_roots_P hB σ p ha (a_mem_roots_P hB p ha)) (Ne.symm hσa)
  set cc := (C.center p - σ (C.center p)) / C.laurentMonomial (C.radiusExponent p) with hcc
  have hxr0 := laurentMonomial_ne_zero hA (C.radiusExponent p)
  have hd0 : C.center p - σ (C.center p) ≠ 0 := sub_ne_zero.2 (Ne.symm hσa)
  have hcc0 : cc ≠ 0 := div_ne_zero hd0 hxr0
  by_cases hccR : cc ∈ C.R
  · left
    rw [e']
    exact ⟨C.R.mul_mem (mem_R_of_pow_chartRootOrder_eq_one hCh hA hS4 (inv_pow_chartRootOrder_eq_one hA hζ)) (C.R.add_mem (C.u p).2 hccR), by rw [← e']; exact hσuK⟩
  have hciR : C.laurentMonomial (C.radiusExponent p) / (C.center p - σ (C.center p)) ∈ C.R := hor.resolve_left hccR
  set ci := C.laurentMonomial (C.radiusExponent p) / (C.center p - σ (C.center p)) with hci
  have hcci : cc * ci = 1 := by rw [hcc, hci]; field_simp

  have hcinu : ¬ IsUnit (⟨ci, hciR⟩ : C.R) := by
    intro hu
    apply hccR
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    have hvE : ci * (v : E) = 1 := congrArg Subtype.val hv
    have : cc = (v : E) := by
      have h1 : cc * ci * (v : E) = cc := by rw [mul_assoc, hvE, mul_one]
      rw [hcci, one_mul] at h1; exact h1.symm
    rw [this]; exact v.2
  have humax : C.u p ∈ maximalIdeal C.R := vars_mem_maximalIdeal hCh.isHenselizationAtOrigin (.inr (.inr p))
  have hcim : (⟨ci, hciR⟩ : C.R) * C.u p ∈ maximalIdeal C.R :=
    Ideal.mul_mem_left _ _ humax
  have h1u : IsUnit (1 + (⟨ci, hciR⟩ : C.R) * C.u p) := by
    by_contra hnu
    have h1m : 1 + (⟨ci, hciR⟩ : C.R) * C.u p ∈ maximalIdeal C.R := (mem_maximalIdeal _).2 hnu
    have := Ideal.sub_mem _ h1m hcim
    rw [add_sub_cancel_right] at this
    exact (maximalIdeal.isMaximal C.R).ne_top ((Ideal.eq_top_iff_one _).2 this)
  obtain ⟨v1, hv1⟩ := h1u.exists_right_inv
  set t : E := 1 + ci * C.uE p with ht
  have htE : ((1 + (⟨ci, hciR⟩ : C.R) * C.u p : C.R) : E) = t := by simp [ht, RationalChart.uE]
  have hv1E : t * (v1 : E) = 1 := by rw [← htE]; exact congrArg Subtype.val hv1
  have ht0 : t ≠ 0 := by intro h0; rw [h0, zero_mul] at hv1E; exact zero_ne_one hv1E
  have hσu : σ (C.uE p) = ζ⁻¹ * cc * t := by
    rw [e', ht]; linear_combination (-(ζ⁻¹ * C.uE p)) * hcci
  right
  refine ⟨?_, ?_, ?_⟩
  · rw [hσu]; exact mul_ne_zero (mul_ne_zero (inv_ne_zero hζ0) hcc0) ht0
  · have hprod : ζ * ci * (v1 : E) * σ (C.uE p) = 1 := by
      rw [hσu]
      calc ζ * ci * (v1 : E) * (ζ⁻¹ * cc * t) = (ζ * ζ⁻¹) * (cc * ci) * (t * v1) := by ring
        _ = 1 := by rw [mul_inv_cancel₀ hζ0, hcci, hv1E]; ring
    have hinv : (σ (C.uE p))⁻¹ = ζ * ci * (v1 : E) := (eq_inv_of_mul_eq_one_left hprod).symm
    refine ⟨?_, C.chartGaloisExtension.inv_mem hσuK⟩
    rw [hinv]; exact C.R.mul_mem (C.R.mul_mem (mem_R_of_pow_chartRootOrder_eq_one hCh hA hS4 hζ) hciR) v1.2
  · obtain ⟨⟨hαK, hαi⟩, hsA, hs0, hcα, hsmon⟩ := h3
    have hsUL : C.IsUnitMulLaurentMonomial s := by
      obtain ⟨u', e'', hu', hu0, hui, hse⟩ := hsmon
      refine ⟨⟨u', hu'.1⟩, IsUnit.of_mul_eq_one ⟨u'⁻¹, hui.1⟩ (Subtype.ext (mul_inv_cancel₀ hu0)),
        fun i => (e'' i : ℤ), ?_⟩
      rw [hse, ← monomial_eq_laurentMonomial]; rfl
    have hα : α = s * C.uE p := by rw [hcα, mul_div_cancel₀ _ hs0]
    have hσs : σ s = s := σ.commutes ⟨s, hV.A_subset_K hsA⟩
    have hσα : σ α = (ζ⁻¹ * t) * (s * ((C.center p - σ (C.center p)) * C.laurentMonomial (-C.radiusExponent p))) := by
      rw [hα, map_mul, hσs, hσu, laurentMonomial_neg hA, hcc]; ring
    have hσαK : σ α ∈ C.chartGaloisExtension := algEquiv_mem_Ktil hV hA hB hS4 σ hαK
    have hσαi : IsIntegral D.A (σ α) := isIntegral_algEquiv_apply (fun z hz => hV.A_subset_K hz) σ hαi
    have hσαR : σ α ∈ C.R := mem_R_of_mem_Ktil_of_isIntegral hV hR hσαK hσαi

    have hunit : IsUnit (⟨ζ⁻¹ * t, C.R.mul_mem (mem_R_of_pow_chartRootOrder_eq_one hCh hA hS4 (inv_pow_chartRootOrder_eq_one hA hζ)) (by rw [← htE]; exact
        (1 + (⟨ci, hciR⟩ : C.R) * C.u p).2)⟩ : C.R) := by
      refine IsUnit.of_mul_eq_one ⟨ζ * (v1 : E), C.R.mul_mem (mem_R_of_pow_chartRootOrder_eq_one hCh hA hS4 hζ) v1.2⟩ (Subtype.ext ?_)
      show ζ⁻¹ * t * (ζ * (v1 : E)) = 1
      calc ζ⁻¹ * t * (ζ * (v1 : E)) = (ζ⁻¹ * ζ) * (t * v1) := by ring
        _ = 1 := by rw [inv_mul_cancel₀ hζ0, hv1E, one_mul]
    have hUL' : C.IsUnitMulLaurentMonomial (σ α) := by
      rw [hσα]
      exact isUnitMulLaurentMonomial_mul hA (isUnitMulLaurentMonomial_of_isUnit hunit) (isUnitMulLaurentMonomial_mul hA hsUL (isUnitMulLaurentMonomial_mul hA hUL (isUnitMulLaurentMonomial_laurentMonomial _)))
    exact exists_S_unit_mul_of_isUnitMulMonomial_of_mem_Ktil hA hσαK (isUnitMulMonomial_of_isUnitMulLaurentMonomial hCh.isHenselizationAtOrigin hA hσαR hUL')

end Chart

end Foliation.AllRanks.Local.TowerCharts
