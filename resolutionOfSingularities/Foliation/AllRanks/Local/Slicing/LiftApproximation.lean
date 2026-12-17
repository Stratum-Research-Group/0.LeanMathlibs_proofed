import Foliation.AllRanks.Local.Slicing.CompletionEmbeddingInjective
import Foliation.AllRanks.Local.Slicing.UnitLaurentMonomials

set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxHeartbeats 3200000

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing MvPowerSeries Statement.RationalCharts Slicing

section

theorem eq_monomial_mul_of_mem_span_prod_pow {R : Type*} [CommRing R] {r : ℕ} (x : Fin r → R) (b : Fin r → ℕ) {c M : ℕ} (hbc : ∀ j, b j ≤ c)
    (hcM : c ≤ M) {ρ : R} (hρ : ρ ∈ Ideal.span {∏ j, x j} ^ M) :
    ∃ ρ' ∈ Ideal.span {∏ j, x j} ^ (M - c), ρ = (∏ j, x j ^ b j) * ρ' := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hρ
  obtain ⟨t, rfl⟩ := hρ
  refine ⟨t * (∏ j, x j) ^ (M - c) * ∏ j, x j ^ (c - b j), ?_, ?_⟩
  · rw [Ideal.span_singleton_pow]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _))
  · rw [← Finset.prod_pow, ← Finset.prod_pow]
    have : ∀ j, x j ^ M = x j ^ b j * (x j ^ (M - c) * x j ^ (c - b j)) := fun j => by
      rw [← pow_add, ← pow_add]; congr 1; have := hbc j; omega
    rw [Finset.prod_congr rfl fun j _ => this j, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    ring

section Close

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {D : UniformizationData k Ω E} {P : SliceChoices D} (Q : SliceLiftChoices P)

theorem fractionImage_truncatedFlow_sub_mem {n ρ : ℕ} (hQ : Q.IsAdmissible n ρ) {f g : E} (hfO : f ∈ chartIntersectBase P.chart) (hgO : g ∈ chartIntersectBase P.chart)
    (w : Q.sliceChart.R) (hw : IsUnit w) (b : Fin Q.sliceChart.r → ℕ) (hgb : P.sliceMapExtendByZero Q.sliceMap g = (w : Q.sliceAmbient) * Q.sliceChart.monomial b)
    (c : ℕ) (hbc : ∀ j, b j ≤ c) (N : ℕ) (hN : 2 * c ≤ N + 1)
    (ebF : Q.ExtendedFractionField) (heb : Q.IsSliceFractionImage (P.sliceMapExtendByZero Q.sliceMap f / P.sliceMapExtendByZero Q.sliceMap g) ebF)
    (x : Q.ExtendedFractionField) (hx : Q.IsFractionImage (truncatedFlow P.normalizedDerivation P.sliceElement N f / truncatedFlow P.normalizedDerivation P.sliceElement N g) x) :
    ∃ η ∈ Ideal.span {Q.boundaryProduct} ^ (N + 1 - 2 * c), x = ebF + algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField η := by
  have hinjΨ := extendedCompletion_comp_completionMap_injective Q hQ
  have hQ0 := hQ
  obtain ⟨hP, hGG, hSl, hcmp, hVh, huth, hepsh, hHO, hMP, hVal, hConv, hRat, hGGH, h1a, h1b, h1c, hgO', hgn, hPsi,
    hψinj, hepsψ, hbe, hbeV, hcmpH, hincl, hβc, hβΦ, hβu, hepsbc, hepsbi, hepsbX, hepsbm, hepsbβ, hsmall⟩ := hQ0
  obtain ⟨hS, hP1, hR1, hR1R, hComp, hSlE⟩ := hP
  have h5 := derivationAndFlowOnCompletion_holds k Ω n ρ E D P.chart P.derivation P.degree P.scalingExponent P.sliceCoordinate P.affineRing hS hP1 P.gradingLattice P.gradingExponent P.boundaryScale hR1 hR1R hComp P.sliceCoefficient P.sliceExponent hSlE
  have hphiO1 : ∀ N, ∀ f ∈ chartIntersectBase P.chart, truncatedFlow P.normalizedDerivation P.sliceElement N f ∈ chartIntersectBase P.chart := h5.2.2.1.2.2.2.1
  let imH : Q.sliceChart.R →+* SliceCompletionWithVariable Q.sliceChart := Q.completionInclusion.comp Q.sliceCompletionMap
  have himH : Function.Injective imH :=
    (injective_of_renameSome Q.completionInclusion hincl.1 hincl.2.1 hincl.2.2).comp (completion_injective_of_isHenselizationAtOrigin hRat.1.isHenselizationAtOrigin hcmpH)
  let xv : Fin Q.sliceChart.r → Option (ChartVars Q.sliceChart) := fun j => some (.inl j)
  have hxpX : ∀ j, imH (Q.sliceChart.monomialParam j) = X (xv j) := fun j => sliceBoundaryInCompletion_eq_X Q hcmpH hincl j
  have hXne : ∀ j, (X (xv j) : SliceCompletionWithVariable Q.sliceChart) ≠ 0 := fun j => by rw [← hxpX]; exact sliceBoundaryInCompletion_ne_zero Q hcmpH hincl j
  have hxpne : ∀ j, ((Q.sliceChart.monomialParam j : Q.sliceChart.R) : Q.sliceAmbient) ≠ 0 := fun j h => hXne j (by
    rw [← hxpX, show Q.sliceChart.monomialParam j = 0 from Subtype.ext h, map_zero])
  have hPPe : Q.boundaryProduct = ∏ j, (X (xv j) : SliceCompletionWithVariable Q.sliceChart) := Finset.prod_congr rfl fun j _ => hxpX j
  have hfR : f ∈ P.chart.R := (mem_chartRing_inf_field_iff.mp hfO).1
  have hgR : g ∈ P.chart.R := (mem_chartRing_inf_field_iff.mp hgO).1
  have hF : truncatedFlow P.normalizedDerivation P.sliceElement N f ∈ P.chart.R := (mem_chartRing_inf_field_iff.mp (hphiO1 N _ hfO)).1
  have hG : truncatedFlow P.normalizedDerivation P.sliceElement N g ∈ P.chart.R := (mem_chartRing_inf_field_iff.mp (hphiO1 N _ hgO)).1
  let fR : Q.sliceChart.R := Q.ψ ⟨Q.sliceMap ⟨f, hfR⟩, Q.sliceMap.mem_range_self _⟩
  let gR : Q.sliceChart.R := Q.ψ ⟨Q.sliceMap ⟨g, hgR⟩, Q.sliceMap.mem_range_self _⟩
  have hfRe : ((fR : Q.sliceChart.R) : Q.sliceAmbient) = P.sliceMapExtendByZero Q.sliceMap f := by rw [psi_apply_of_mem_chartRing_inf_field Q hPsi ⟨f, hfR⟩ hfO, sliceMapExtendByZero_apply_of_mem Q hfR]
  have hgRe : ((gR : Q.sliceChart.R) : Q.sliceAmbient) = P.sliceMapExtendByZero Q.sliceMap g := by rw [psi_apply_of_mem_chartRing_inf_field Q hPsi ⟨g, hgR⟩ hgO, sliceMapExtendByZero_apply_of_mem Q hgR]
  have hg0 : P.sliceMapExtendByZero Q.sliceMap g ≠ 0 := by
    rw [hgb]
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hxpne j))
    intro h0
    exact hw.ne_zero (Subtype.ext h0)

  have hmE : imH (sliceScaleMonomial Q.sliceChart Q.scaleExponent) ∈ Ideal.span {∏ j, (X (xv j) : SliceCompletionWithVariable Q.sliceChart)} := by
    unfold sliceScaleMonomial
    rw [map_prod, Ideal.mem_span_singleton]
    refine ⟨∏ j, X (xv j) ^ (Q.scaleExponent j - 1), ?_⟩
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_pow, hxpX, ← pow_succ', Nat.sub_add_cancel (hbe j)]
  have hspan : Ideal.span {imH (sliceScaleMonomial Q.sliceChart Q.scaleExponent)} ^ (N + 1) ≤ Ideal.span {∏ j, (X (xv j) : SliceCompletionWithVariable Q.sliceChart)} ^ (N + 1) :=
    Ideal.pow_right_mono ((Ideal.span_singleton_le_iff_mem _).mpr hmE) _
  have hcF : Q.βb (Q.completionMap ⟨_, hF⟩) - imH fR ∈ Ideal.span {∏ j, (X (xv j) : SliceCompletionWithVariable Q.sliceChart)} ^ (N + 1) :=
    hspan (hsmall N ⟨f, hfR⟩ hF)
  have hcG : Q.βb (Q.completionMap ⟨_, hG⟩) - imH gR ∈ Ideal.span {∏ j, (X (xv j) : SliceCompletionWithVariable Q.sliceChart)} ^ (N + 1) :=
    hspan (hsmall N ⟨g, hgR⟩ hG)
  have hr : 0 < Q.sliceChart.r := by
    by_contra h0
    have h0' : Q.sliceChart.r = 0 := by omega
    haveI : IsEmpty (Fin Q.sliceChart.r) := by rw [h0']; exact Fin.isEmpty'
    have hm : sliceScaleMonomial Q.sliceChart Q.scaleExponent = 1 := by unfold sliceScaleMonomial; simp
    have he0 : 0 < Q.sliceValue := hMP.2.2.2.2.2.2.2.2.1
    rw [hm, map_one] at hbeV
    simp [Curves.Local.Derivations.addValReal] at hbeV
    linarith

  let Xb : SliceCompletionWithVariable Q.sliceChart := ∏ j, X (xv j) ^ b j
  have hXb : Xb = imH (∏ j, Q.sliceChart.monomialParam j ^ b j) := by simp only [Xb, map_prod, map_pow, hxpX]
  have hGe : imH gR = imH w * Xb := by
    rw [hXb, ← map_mul]
    congr 1
    apply Subtype.ext
    rw [hgRe, hgb]
    simp [RationalChart.monomial]

  set ΨF := Q.βb (Q.completionMap ⟨_, hF⟩) with hΨF
  set ΨG := Q.βb (Q.completionMap ⟨_, hG⟩) with hΨG
  rw [hPPe]
  obtain ⟨t, ht, hte⟩ := eq_monomial_mul_of_mem_span_prod_pow (fun j => (X (xv j) : SliceCompletionWithVariable Q.sliceChart)) b hbc (M := N + 1) (by omega) hcG
  have htm : t ∈ IsLocalRing.maximalIdeal (SliceCompletionWithVariable Q.sliceChart) := span_prod_X_pow_le_maximalIdeal xv hr (by omega) ht
  obtain ⟨W, hW⟩ := hw.map imH
  have hWt : IsUnit (imH w + t) := by
    have h1 : imH w + t = imH w * (1 + ↑W⁻¹ * t) := by
      rw [_root_.mul_add, _root_.mul_one, ← _root_.mul_assoc, ← hW, Units.mul_inv, _root_.one_mul]
    rw [h1]
    exact (hw.map imH).mul (isUnit_one_add_of_mem_maximalIdeal (Ideal.mul_mem_left _ _ htm))
  obtain ⟨V, hV⟩ := hWt
  have hΨGe : ΨG = Xb * (imH w + t) := by
    have : ΨG = imH gR + (ΨG - imH gR) := by ring
    rw [this, hte, hGe]; ring

  set ν := (ΨF - imH fR) * imH w - imH fR * t with hν
  have hνm : ν ∈ Ideal.span {∏ j, (X (xv j) : SliceCompletionWithVariable Q.sliceChart)} ^ (N + 1 - c) := by
    refine Ideal.sub_mem _ (Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right (by omega) hcF))
      (Ideal.mul_mem_left _ _ ht)
  obtain ⟨ν2, hν2, hν2e⟩ := eq_monomial_mul_of_mem_span_prod_pow (fun j => (X (xv j) : SliceCompletionWithVariable Q.sliceChart)) b hbc (M := N + 1 - c) (by omega) hνm
  let η : SliceCompletionWithVariable Q.sliceChart := ν2 * ↑W⁻¹ * ↑V⁻¹
  refine ⟨η, ?_, ?_⟩
  · exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (by rwa [show N + 1 - c - c = N + 1 - 2 * c by omega] at hν2))
  ·
    have hXb0 : Xb ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hXne j)
    have hid : ΨF * imH gR = ΨG * imH fR + ΨG * imH gR * η := by
      have hν2e' : ν = Xb * ν2 := hν2e
      rw [hν] at hν2e'
      have e1 : ΨF * imH gR - ΨG * imH fR = Xb * Xb * ν2 := by
        rw [hGe, hΨGe]; linear_combination Xb * hν2e'
      have e2 : ΨG * imH gR * η = Xb * Xb * ν2 := by
        simp only [η]
        rw [hΨGe, hGe, ← hV, ← hW]
        have hVV : (↑V : SliceCompletionWithVariable Q.sliceChart) * ↑V⁻¹ = 1 := Units.mul_inv V
        have hWW : (↑W : SliceCompletionWithVariable Q.sliceChart) * ↑W⁻¹ = 1 := Units.mul_inv W
        linear_combination (Xb * Xb * ν2 * ↑W * ↑W⁻¹) * hVV + (Xb * Xb * ν2) * hWW
      linear_combination e1 - e2
    have hXb0' : Xb ≠ 0 := hXb0
    have hΨG0 : ΨG ≠ 0 := by rw [hΨGe, ← hV]; exact mul_ne_zero hXb0 V.ne_zero
    have hG0 : imH gR ≠ 0 := by rw [hGe, ← hW]; exact mul_ne_zero W.ne_zero hXb0
    have hinjF := IsFractionRing.injective (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField
    have hAΨG0 : algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField ΨG ≠ 0 := (map_ne_zero_iff _ hinjF).mpr hΨG0
    have hAG0 : algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (imH gR) ≠ 0 := (map_ne_zero_iff _ hinjF).mpr hG0
    have hGE0 : truncatedFlow P.normalizedDerivation P.sliceElement N g ≠ 0 := by
      intro h0
      apply hΨG0
      have : (⟨_, hG⟩ : P.chart.R) = 0 := Subtype.ext h0
      rw [hΨG, this, map_zero, map_zero]
    have hxe : x = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField ΨF / algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField ΨG :=
      isFractionImage_unique Q hQ hx ⟨⟨_, hF⟩, ⟨_, hG⟩, hGE0, rfl, (mul_div_cancel₀ _ hAΨG0).symm⟩
    have hgR0 : ((gR : Q.sliceChart.R) : Q.sliceAmbient) ≠ 0 := by rw [hgRe]; exact hg0
    have hebe : ebF = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (imH fR) / algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (imH gR) :=
      fractionImage_unique (S := Q.sliceChart.R) (im := imH) himH heb
        ⟨fR, gR, hgR0, by rw [hfRe, hgRe], (mul_div_cancel₀ _ hAG0).symm⟩
    have hid' := congrArg (algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField) hid
    simp only [map_mul, RingHom.map_add] at hid'
    rw [hxe, hebe, eq_comm, div_add' _ _ _ hAG0, div_eq_div_iff hAG0 hAΨG0]
    linear_combination -hid'

end Close

end

end Foliation.AllRanks.Local.Slicing
