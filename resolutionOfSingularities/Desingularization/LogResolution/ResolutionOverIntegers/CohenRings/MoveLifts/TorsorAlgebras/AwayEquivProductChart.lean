import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.HomogeneousOfWeight
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.WeightedHomogeneity

open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

noncomputable def quotientLocalizationMap {Rb : Type u} [CommRing Rb] (πb : Rb) {N1 : ℕ} (H : MvPolynomial (Fin N1) Rb) :
    MvPolynomialModUniformizer πb N1 →+* AwayModUniformizer πb H :=
  Ideal.quotientMap _ (algebraMap (MvPolynomial (Fin N1) Rb) (Localization.Away H)) (by
    rw [Ideal.span_le]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact Ideal.mem_comap.2 (Ideal.subset_span rfl))

theorem quotientLocalizationMap_mk {Rb : Type u} [CommRing Rb] (πb : Rb) {N1 : ℕ} (H P : MvPolynomial (Fin N1) Rb) :
    quotientLocalizationMap πb H (Ideal.Quotient.mk _ P) = Ideal.Quotient.mk _ (algebraMap _ _ P) := by
  simp [quotientLocalizationMap, Ideal.quotientMap_mk]

theorem existsEvalModUniformizerAndInvolution : ExistsEvalModUniformizerAndInvolution.{u} := by
  intro Rb _ πb E _ N1 nB q bP ε τ h' H₁ H s hε hH1 hdiv hs hri
  obtain ⟨r, i, hr, hiC, hiX, hii⟩ := hri
  have hrz : ∀ z, r (algebraMap _ _ z) = algebraMap (MvPolynomial (Fin nB) E) (Localization.Away (τ.h * h')) z :=
    fun z => RingHom.congr_fun hr z
  have hu : IsUnit ((quotientLocalizationMap πb H).comp ε (τ.h * h')) := by
    rw [RingHom.comp_apply, ← hH1, quotientLocalizationMap_mk]
    obtain ⟨c, rfl⟩ := hdiv
    have := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (H₁ * c)) (H₁ * c)
    rw [map_mul] at this
    exact (isUnit_of_mul_isUnit_left this).map _
  set sb₁ : Localization.Away (τ.h * h') →+* AwayModUniformizer πb H := IsLocalization.Away.lift (τ.h * h') hu with hsb₁
  have hsb₁z : ∀ z : MvPolynomial (Fin nB) E, sb₁ (algebraMap _ _ z) = quotientLocalizationMap πb H (ε z) := fun z => by simp [hsb₁]
  have hsC : ∀ e, sb₁ (algebraMap (MvPolynomial (Fin nB) E) _ (MvPolynomial.C e)) = s e := by
    intro e
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (q e)
    rw [hsb₁z, hε.1 e x hx.symm, quotientLocalizationMap_mk, hs e x hx.symm]
  refine ⟨sb₁.comp r, sb₁.comp (i.comp r), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext e
    simp only [RingHom.comp_apply, ZeroSectionNbhdMap.baseMap, hrz, hsC]
  · intro c
    simp only [RingHom.comp_apply, ZeroSectionNbhdMap.fiberCoord, hrz, hsb₁z, hε.2 c, quotientLocalizationMap_mk]
  · intro z P hz
    simp only [RingHom.comp_apply, hrz, hsb₁z, hz, quotientLocalizationMap_mk]
  · ext e
    simp only [RingHom.comp_apply, ZeroSectionNbhdMap.baseMap, hrz, hiC]
  · intro c
    simp only [RingHom.comp_apply, ZeroSectionNbhdMap.fiberCoord, hrz, hiX, map_neg]
  · ext e
    simp only [RingHom.comp_apply]
    rw [← hiC e, ← RingHom.comp_apply i i, hii, RingHom.id_apply, hsC]

theorem awayEquivProductChart : AwayEquivProductChart.{u} := by
  intro kb Kb K _ _ _ _ _ N1 ib β Rb H hind hH
  classical
  set φ : Rb →+* K := ib.toRingHom.comp Rb.val.toRingHom with hφ
  set Φ : MvPolynomial (Fin N1) Rb →+* K := MvPolynomial.eval₂Hom φ β with hΦ
  have hh : MvPolynomial.aeval β (MvPolynomial.map φ H) = Φ H := by
    simp [hΦ, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
  rw [hh]
  let ψ : Rb →+* ib.fieldRange := φ.codRestrict ib.fieldRange (fun x => (AlgHom.mem_fieldRange).2 ⟨x, rfl⟩)
  have hψ : Function.Injective ψ := by
    intro x y hxy
    have := congrArg Subtype.val hxy
    exact Subtype.ext (ib.toRingHom.injective this)
  have hΦψ : ∀ P, Φ P = MvPolynomial.aeval (R := ib.fieldRange) β (MvPolynomial.map ψ P) := by
    intro P
    simp only [hΦ, MvPolynomial.coe_eval₂Hom, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    rfl
  have hinj : Function.Injective Φ := by
    intro P Q hPQ
    rw [hΦψ, hΦψ] at hPQ
    exact MvPolynomial.map_injective ψ hψ (hind hPQ)
  have hH0 : Φ H ≠ 0 := (map_ne_zero_iff Φ hinj).2 hH
  have hu : IsUnit (Φ H) := isUnit_iff_ne_zero.2 hH0
  set L : Localization.Away H →+* K := IsLocalization.Away.lift H hu with hL
  have hLa : ∀ P, L (algebraMap _ _ P) = Φ P := fun P => by simp [hL]
  have hLinj : Function.Injective L := by
    rw [hL, IsLocalization.Away.lift, IsLocalization.lift_injective_iff]
    intro x y
    have hi := IsLocalization.injective (Localization.Away H) (powers_le_nonZeroDivisors_of_noZeroDivisors hH)
    exact ⟨fun h => congrArg Φ (hi h), fun h => congrArg _ (hinj h)⟩
  have hΦmem : ∀ P, Φ P ∈ productChart ib β Rb (Φ H) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨a, a.2, by simp [hΦ, hφ]⟩))
    | add P Q hP hQ => rw [map_add]; exact add_mem hP hQ
    | mul_X P n hP =>
      rw [map_mul]
      exact mul_mem hP (Algebra.subset_adjoin (Or.inl (Or.inr ⟨n, by simp [hΦ]⟩)))
  have hinvmem : (Φ H)⁻¹ ∈ productChart ib β Rb (Φ H) := Algebra.subset_adjoin (Or.inr rfl)
  have hmem : ∀ z, L z ∈ productChart ib β Rb (Φ H) := by
    intro z
    obtain ⟨⟨P, ⟨_, n, rfl⟩⟩, hz⟩ := IsLocalization.surj (Submonoid.powers H) z
    simp only at hz
    have h2 := congrArg L hz
    rw [map_mul, hLa, hLa, map_pow] at h2
    have : L z = Φ P * (Φ H)⁻¹ ^ n := by
      rw [← h2, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hH0), mul_one]
    rw [this]
    exact mul_mem (hΦmem P) (pow_mem hinvmem n)
  have hsurj : ∀ y ∈ productChart ib β Rb (Φ H), y ∈ L.range := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with (⟨a, ha, rfl⟩ | ⟨b, rfl⟩) | hx
      · exact ⟨algebraMap _ _ (MvPolynomial.C (⟨a, ha⟩ : Rb)), by rw [hLa]; simp [hΦ, hφ]⟩
      · exact ⟨algebraMap _ _ (MvPolynomial.X b), by rw [hLa]; simp [hΦ]⟩
      · rw [Set.mem_singleton_iff] at hx
        subst hx
        refine ⟨IsLocalization.Away.invSelf H, ?_⟩
        have h1 := congrArg L (IsLocalization.Away.mul_invSelf (S := Localization.Away H) H)
        rw [map_mul, hLa, map_one] at h1
        exact (eq_inv_of_mul_eq_one_right h1)
    | algebraMap c =>
      exact ⟨algebraMap _ _ (MvPolynomial.C (algebraMap kb Rb c)), by rw [hLa]; simp [hΦ, hφ]⟩
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  refine ⟨RingEquiv.ofBijective (L.codRestrict (productChart ib β Rb (Φ H)) hmem) ⟨?_, ?_⟩, ?_, ?_⟩
  · intro a b hab
    exact hLinj (congrArg Subtype.val hab)
  · rintro ⟨y, hy⟩
    obtain ⟨z, hz⟩ := hsurj y hy
    exact ⟨z, Subtype.ext hz⟩
  · intro x
    show L _ = _
    rw [hLa]
    simp [hΦ, hφ]
  · intro b
    show L _ = _
    rw [hLa]
    simp [hΦ]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.WeightedHomogeneity
