import Foliation.AllRanks.Local.Slicing.LaurentMonomialIdentities

universe u

namespace Foliation.AllRanks.Local.Slicing

section

open Statement.RationalCharts MvPowerSeries Slicing CodimOne.Local

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E} {P : SliceChoices D}

set_option maxHeartbeats 1000000 in
theorem exists_nonzeroDegree_lift_imgF {n ρ : ℕ} (Q : SliceLiftChoices P) (hQ : Q.IsAdmissible n ρ)
    (p : Fin Q.sliceChart.c) (al' : Fin D.numBoundary → ℤ) (hap : Q.sliceChart.center p = 0)
    (fb gb : Q.sliceAmbient) (k₀ : Q.sliceAmbient) (hk₀ : k₀ ∈ P.sliceField Q.sliceMap)
    (hfbk : fb = k₀ * laurentMonomial (P.sliceScaledBoundary Q.sliceMap) (Sum.elim 0 al'))
    (hgbA : gb ∈ P.sliceAffineRing Q.sliceMap) (hgb0 : gb ≠ 0) (hgbU : Q.sliceChart.IsUnitMulMonomial gb)
    (hfg : fb / gb = Q.sliceChart.y p * laurentMonomial Q.unitFactor (-al')) :
    ∀ f g : E, f ∈ scaledBoundaryNormalization P.chart P.boundaryScale → IsHomogeneousForSecondGrading P.chart P.boundaryScale (Sum.elim 0 al') f → P.sliceMapExtendByZero Q.sliceMap f = fb →
      g ∈ chartIntersectBase P.chart → P.sliceMapExtendByZero Q.sliceMap g = gb →
      ∃ (bL : Fin Q.sliceChart.r → ℤ) (D0 : ℕ), ∀ N : ℕ, D0 ≤ N →
        ∃ k₂ ∈ D.K, truncatedFlow P.normalizedDerivation P.sliceElement N f = k₂ * laurentMonomial (scaledBoundary P.chart P.boundaryScale) (Sum.elim 0 al') ∧
          IsHomogeneousOfDegree D al' (k₂ / truncatedFlow P.normalizedDerivation P.sliceElement N g * laurentMonomial D.n al') ∧
          ∃ (w s : SliceCompletionWithVariable Q.sliceChart), IsUnit w ∧ Q.IsBoundarySmall (N + 1 - D0) s ∧
            Q.IsFractionImage (k₂ / truncatedFlow P.normalizedDerivation P.sliceElement N g * laurentMonomial D.n al')
              (algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField w * Q.completionLaurentMonomial bL *
                algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.completionInclusion (Q.sliceCompletionMap (Q.sliceChart.u p)) + s)) := by
  classical
  intro f g hfO hfH hjf hgO hjg
  have hQ' := hQ
  obtain ⟨hP, -, -, hcmp, hVh, huth, -, hHO, hMP, -, -, hRat, -, h1a, h1b, -, -, -, hPsi, -, -, hbe, -, hcmpH,
    hincl, -, -, -, -, -, -, -, -, hsmall⟩ := hQ
  obtain ⟨hS, hP1, hR1, hR1R, hComp, hSlE⟩ := hP
  have h5 := derivationAndFlowOnCompletion_holds k Ω n ρ E D P.chart P.derivation P.degree P.scalingExponent P.sliceCoordinate P.affineRing hS hP1 P.gradingLattice P.gradingExponent P.boundaryScale hR1 hR1R hComp P.sliceCoefficient P.sliceExponent hSlE
  have hphiO1 : ∀ N, ∀ f ∈ chartIntersectBase P.chart, truncatedFlow P.normalizedDerivation P.sliceElement N f ∈ chartIntersectBase P.chart := h5.2.2.1.2.2.2.1
  have hphiOsh : ∀ N, ∀ f ∈ scaledBoundaryNormalization P.chart P.boundaryScale, truncatedFlow P.normalizedDerivation P.sliceElement N f ∈ scaledBoundaryNormalization P.chart P.boundaryScale := h5.2.2.1.2.2.2.2.1
  have hphiHom : ∀ N c z, IsHomogeneousForSecondGrading P.chart P.boundaryScale c z → IsHomogeneousForSecondGrading P.chart P.boundaryScale c (truncatedFlow P.normalizedDerivation P.sliceElement N z) := h5.2.2.1.2.2.2.2.2
  have hN1 : 0 < P.gradingExponent := hR1.1
  have hOshR : ∀ z ∈ scaledBoundaryNormalization P.chart P.boundaryScale, z ∈ P.chart.R := fun z hz => ((hR1R.2.2.2.1 z).mpr hz).1
  have hfR : f ∈ P.chart.R := hOshR f hfO
  have hinj : Function.Injective (fun z : Q.sliceChart.R => Q.completionInclusion (Q.sliceCompletionMap z)) :=
    (injective_of_renameSome Q.completionInclusion hincl.1 hincl.2.1 hincl.2.2).comp (completion_injective_of_isHenselizationAtOrigin hRat.1.isHenselizationAtOrigin hcmpH)
  have hxb : ∀ j, Q.completionInclusion (Q.sliceCompletionMap (Q.sliceChart.monomialParam j)) = X (some (.inl j)) := fun j => by
    rw [show Q.sliceChart.monomialParam j = Q.sliceChart.vars (.inl j) from rfl, hcmpH.2, hincl.1]
  have hr : 0 < Q.sliceChart.r := by
    rcases Nat.eq_zero_or_pos Q.sliceChart.r with h0 | h0
    · exfalso
      obtain ⟨c, -, hc⟩ := hRat.2.1.2.2.2.2.2.2.1 Q.sliceValue hMP.2.2.2.2.2.2.1
      have he := hMP.2.2.2.2.2.2.2.2.1
      have : (∑ i : Fin Q.sliceChart.r, (c i : ℝ) * Q.sliceChart.valuationXPrime i) = 0 := by
        apply Finset.sum_eq_zero; intro i _; exact absurd i.2 (by omega)
      rw [hc, this] at he; exact lt_irrefl _ he
    · exact h0
  have hPPm : Q.boundaryProduct ∈ CodimOne.Local.powerSeriesMaximalIdeal (Option (ChartVars Q.sliceChart)) Q.sliceChart.κ := by
    have : Q.sliceBoundaryInCompletion ⟨0, hr⟩ ∣ Q.boundaryProduct := Finset.dvd_prod_of_mem _ (Finset.mem_univ _)
    refine Ideal.mem_of_dvd _ this ?_
    show Q.completionInclusion (Q.sliceCompletionMap (Q.sliceChart.monomialParam ⟨0, hr⟩)) ∈ _
    rw [hxb]; exact Ideal.subset_span ⟨_, rfl⟩
  have hunit1 : ∀ m, 1 ≤ m → ∀ s, Q.IsBoundarySmall m s → IsUnit (1 + s) := by
    intro m hm s hs
    have hs1 : s ∈ CodimOne.Local.powerSeriesMaximalIdeal (Option (ChartVars Q.sliceChart)) Q.sliceChart.κ := by
      have := Ideal.pow_le_pow_right hm hs
      rw [pow_one] at this
      exact (Ideal.span_singleton_le_iff_mem _).mpr hPPm this
    rw [MvPowerSeries.isUnit_iff_constantCoeff, map_add, map_one]
    have := (mem_varsIdeal_pow_iff 1 s).mp (by rw [pow_one]; exact hs1) 0 (by simp)
    rw [coeff_zero_eq_constantCoeff_apply] at this
    rw [this, add_zero]; exact isUnit_one
  have hxp : ∀ j, ((Q.sliceChart.monomialParam j : Q.sliceChart.R) : Q.sliceAmbient) ≠ 0 := fun j h0 => by
    apply hRat.2.1.2.2.2.1 j
    have : Q.sliceChart.monomialParam j = 0 := Subtype.ext h0
    rw [this, map_zero]
  have hxp0 : ∀ j, Q.sliceChart.monomialParam j ≠ 0 := fun j h => hxp j (by rw [h]; rfl)
  have hX : ∀ j, algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.sliceBoundaryInCompletion j) ≠ 0 := fun j => fracImageOfSliceChart_ne_zero Q hinj (hxp0 j)
  have hxbne : ∀ j, Q.sliceBoundaryInCompletion j ≠ 0 := fun j h => hX j (by rw [h, map_zero])

  obtain ⟨wg, hwg, bg, hgbeq⟩ := hgbU
  have hgbR : gb ∈ Q.sliceChart.R := by
    rw [hgbeq]; exact Q.sliceChart.R.mul_mem wg.2 (Q.sliceChart.R.prod_mem (fun j _ => Q.sliceChart.R.pow_mem (Q.sliceChart.monomialParam j).2 _))
  have hfacg := ((sliceChartDegreeZeroApprox k Ω n ρ E D P Q hQ' gb gb hgbR hgbR hgbA hgbA hgb0 ⟨wg, hwg, bg, hgbeq⟩ g g hgO hgO
    hjg hjg).2.2 wg bg hwg hgbeq).1
  have hThgb : fracImageOfSliceChart Q ⟨gb, hgbR⟩ = fracImageOfSliceChart Q wg * Q.completionLaurentMonomial (fun j => (bg j : ℤ)) := by
    have e : (⟨gb, hgbR⟩ : Q.sliceChart.R) = wg * ∏ j, Q.sliceChart.monomialParam j ^ bg j := Subtype.ext (by
      show gb = ((wg * ∏ j, Q.sliceChart.monomialParam j ^ bg j : Q.sliceChart.R) : Q.sliceAmbient); rw [hgbeq]; simp [RationalChart.monomial])
    rw [e, completionLaurentMonomial_natCast']; unfold SliceLiftChoices.completionMonomial SliceLiftChoices.sliceBoundaryInCompletion; simp only [fracImageOfSliceChart, map_mul, map_prod, map_pow]

  have hyp : Q.sliceChart.y p = (Q.sliceChart.u p : Q.sliceAmbient) * Q.sliceChart.laurentMonomial (Q.sliceChart.radiusExponent p) := by
    have := (hRat.2.2.1 p).1; rw [hap, sub_zero] at this; exact this.symm
  choose W hW β hβ using h1b
  choose U bj hU hBzs using fun j => completion_zs_eq_unit_mul_completionMonomial Q hQ' hR1R j
  obtain ⟨wn, hwnU, hnwn⟩ := hComp.2 al'

  set c : Fin P.chart.r → ℤ := fun j => boundaryExponentSum P.chart al' (.inl j) with hc
  have hcAl : boundaryExponentSum P.chart al' = Sum.elim c al' := by
    funext b
    cases b with
    | inl j => rfl
    | inr i =>
      simp only [Sum.elim_inr, boundaryExponentSum, boundaryExponent, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      simp
  have hn : laurentMonomial D.n al' = wn * ((∏ j, scaledBoundary P.chart P.boundaryScale (.inl j) ^ c j) * ∏ i, scaledBoundary P.chart P.boundaryScale (.inr i) ^ al' i) := by
    rw [hnwn, hcAl]; unfold laurentMonomial; rw [Fintype.prod_sum_type]; rfl

  have hfbjH : Q.sliceMap ⟨f, hfR⟩ = fb := by rw [← sliceMapExtendByZero_apply_of_mem Q hfR]; exact hjf
  have hψfb : ((Q.ψ ⟨Q.sliceMap ⟨f, hfR⟩, Q.sliceMap.mem_range_self _⟩ : Q.sliceChart.R) : Q.sliceAmbient) = Q.galoisTwist fb := by
    rw [sliceChartHom_eq_sliceAut_of_mem_scaledBoundaryNormalization Q hPsi ⟨f, hfR⟩ hfO, hfbjH]
  choose ζ hζ hgζ using fun b => exists_rootOfUnity_sliceAut_zb Q hR1 hR1R b
  have hζ2 : (∏ i, ζ (.inr i) ^ al' i) ^ P.gradingExponent = 1 := by
    rw [← Finset.prod_pow]
    exact Finset.prod_eq_one (fun i _ => by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζ, one_zpow])
  obtain ⟨hζ2R, hζ2U⟩ := rootOfUnity_isUnit_sliceChart Q hRat hN1 _ hζ2
  have hgfb : Q.galoisTwist fb = (∏ i, ζ (.inr i) ^ al' i) * fb := by
    have hk : Q.galoisTwist k₀ = k₀ := Q.galoisTwist.commutes ⟨k₀, hk₀⟩
    rw [hfbk, map_mul, hk, laurentMonomial_sumElim_zero, map_prod]
    simp only [map_zpow₀, hgζ, mul_zpow, Finset.prod_mul_distrib]
    ring
  have hups0 : ∀ i, ((W i : Q.sliceChart.R) : Q.sliceAmbient) * Q.sliceChart.laurentMonomial (β i) ≠ 0 := fun i => by
    rw [← hβ i]; intro h; have := (hHO.2.2.2.2 i).2.1; rw [h, zero_pow (by omega)] at this; exact this rfl
  have hfbEH : fb = ((wg : Q.sliceAmbient) * Q.sliceChart.laurentMonomial (fun j => (bg j : ℤ))) *
      (((Q.sliceChart.u p : Q.sliceChart.R) : Q.sliceAmbient) * Q.sliceChart.laurentMonomial (Q.sliceChart.radiusExponent p)) *
      ∏ i, (((W i : Q.sliceChart.R) : Q.sliceAmbient) * Q.sliceChart.laurentMonomial (β i)) ^ (-al' i) := by
    have := (div_eq_iff hgb0).mp hfg
    rw [this, hyp, hgbeq, monomial_eq_laurentMonomial, show laurentMonomial Q.unitFactor (-al') = ∏ i, Q.unitFactor i ^ (-al' i) from rfl]
    simp only [hβ]; ring
  have hImg1 : Q.IsSliceFractionImage (Q.galoisTwist fb) (fracImageOfSliceChart Q ⟨_, hζ2R⟩ * ((fracImageOfSliceChart Q wg * Q.completionLaurentMonomial (fun j => (bg j : ℤ))) *
      (fracImageOfSliceChart Q (Q.sliceChart.u p) * Q.completionLaurentMonomial (Q.sliceChart.radiusExponent p)) * ∏ i, (fracImageOfSliceChart Q (W i) * Q.completionLaurentMonomial (β i)) ^ (-al' i))) := by
    rw [hgfb, hfbEH]
    exact isSliceFractionImage_mul Q (isSliceFractionImage_fracImageOfSliceChart Q ⟨_, hζ2R⟩) (isSliceFractionImage_mul Q (isSliceFractionImage_mul Q (isSliceFractionImage_mul Q (isSliceFractionImage_fracImageOfSliceChart Q wg)
      (isSliceFractionImage_laurentMonomial Q hxp hX _)) (isSliceFractionImage_mul Q (isSliceFractionImage_fracImageOfSliceChart Q _) (isSliceFractionImage_laurentMonomial Q hxp hX _)))
      (isSliceFractionImage_prod Q _ _ _ (fun i _ => isSliceFractionImage_zpow Q (isSliceFractionImage_mul Q (isSliceFractionImage_fracImageOfSliceChart Q (W i)) (isSliceFractionImage_laurentMonomial Q hxp hX _))
        (hups0 i) (mul_ne_zero (fracImageOfSliceChart_ne_zero Q hinj (hW i).ne_zero) (completionLaurentMonomial_ne_zero Q hX _)) _)))
  have hImg2 : Q.IsSliceFractionImage (Q.galoisTwist fb) (fracImageOfSliceChart Q (Q.ψ ⟨Q.sliceMap ⟨f, hfR⟩, Q.sliceMap.mem_range_self _⟩)) := by
    rw [← hψfb]; exact isSliceFractionImage_fracImageOfSliceChart Q _
  have hThψ := isSliceFractionImage_unique Q hinj hImg2 hImg1
  have hPW : ∏ i, (fracImageOfSliceChart Q (W i) * Q.completionLaurentMonomial (β i)) ^ (-al' i) =
      (∏ i, fracImageOfSliceChart Q (W i) ^ (-al' i)) * Q.completionLaurentMonomial (∑ i, (-al' i) • β i) := by
    rw [← prod_zpow_completionLaurentMonomial Q hX, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => mul_zpow _ _ _)
  rw [hPW] at hThψ

  set Lb : Fin Q.sliceChart.r → ℤ := ∑ i, (-al' i) • β i with hLb
  set Lc : Fin Q.sliceChart.r → ℤ := ∑ j, c j • (fun l => (bj j l : ℤ)) with hLc
  set L : Fin Q.sliceChart.r → ℤ := (fun j => (bg j : ℤ)) + Q.sliceChart.radiusExponent p + Lb with hL
  refine ⟨Lc + Q.sliceChart.radiusExponent p + Lb, max (Finset.univ.sup bg) (Finset.univ.sup (fun l => (L l).toNat)), fun N hN => ?_⟩
  set D0 := max (Finset.univ.sup bg) (Finset.univ.sup (fun l => (L l).toNat)) with hD0
  obtain ⟨k₂, hk₂K, hk₂⟩ := hphiHom N _ f hfH
  have hgNO := hphiO1 N g hgO
  have hgNK := (mem_chartRing_inf_field_iff.mp hgNO).2
  have hgNR := (mem_chartRing_inf_field_iff.mp hgNO).1
  have hfNR := hOshR _ (hphiOsh N f hfO)
  refine ⟨k₂, hk₂K, hk₂, ⟨k₂ / truncatedFlow P.normalizedDerivation P.sliceElement N g, D.K.div_mem hk₂K hgNK, rfl⟩, ?_⟩
  have hsupD : Finset.univ.sup bg ≤ D0 := le_max_left _ _
  have hbgN : ∀ j, bg j ≤ N := fun j =>
    le_trans (Finset.le_sup (f := bg) (Finset.mem_univ j)) (le_trans hsupD hN)
  obtain ⟨sg, hsg, hβg⟩ := hfacg N hgNR hbgN
  have hsm := hsmall N ⟨f, hfR⟩ hfNR
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hsm
  obtain ⟨t, ht⟩ := hsm
  have hM : Q.completionInclusion (Q.sliceCompletionMap (sliceScaleMonomial Q.sliceChart Q.scaleExponent)) = ∏ j, Q.sliceBoundaryInCompletion j ^ Q.scaleExponent j := by
    unfold sliceScaleMonomial; rw [map_prod, map_prod]; simp only [map_pow]; rfl
  rw [hM] at ht

  let Wu : Fin D.numBoundary → (SliceCompletionWithVariable Q.sliceChart)ˣ := fun i => (((hW i).map Q.sliceCompletionMap).map Q.completionInclusion).unit
  have hWu : ∀ i, ((Wu i : (SliceCompletionWithVariable Q.sliceChart)ˣ) : SliceCompletionWithVariable Q.sliceChart) = Q.completionInclusion (Q.sliceCompletionMap (W i)) := fun i => IsUnit.unit_spec _
  let Uu : Fin P.chart.r → (SliceCompletionWithVariable Q.sliceChart)ˣ := fun j => (hU j).unit
  have hUu : ∀ j, ((Uu j : (SliceCompletionWithVariable Q.sliceChart)ˣ) : SliceCompletionWithVariable Q.sliceChart) = U j := fun j => IsUnit.unit_spec _
  have hζw : IsUnit (Q.completionInclusion (Q.sliceCompletionMap (⟨_, hζ2R⟩ * wg))) := ((hζ2U.mul hwg).map Q.sliceCompletionMap).map Q.completionInclusion
  have hLle : ∀ l, L l + ((N + 1 - D0 : ℕ) : ℤ) ≤ (N : ℤ) + 1 := by
    intro l
    have h1 : (L l).toNat ≤ D0 :=
      le_trans (Finset.le_sup (f := fun l => (L l).toNat) (Finset.mem_univ l)) (le_max_right _ _)
    have h2 : L l ≤ ((L l).toNat : ℤ) := Int.self_le_toNat _
    have h3 : D0 ≤ N := hN
    omega
  obtain ⟨δ, hδ, hδeq⟩ := exists_mem_pow_mul_unit_laurentMonomial_eq (K := Q.ExtendedFractionField) Q.sliceBoundaryInCompletion hxbne Q.scaleExponent hbe N (N + 1 - D0) L hLle t
    (Q.completionInclusion (Q.sliceCompletionMap (⟨_, hζ2R⟩ * wg)) * ↑(∏ i, Wu i ^ (-al' i))) (hζw.mul (Units.isUnit _))
  have hm1 : 1 ≤ N + 1 - Finset.univ.sup bg := by
    have : Finset.univ.sup bg ≤ N := Finset.sup_le (fun j _ => hbgN j)
    omega
  obtain ⟨ug, hug⟩ := hunit1 _ hm1 sg hsg
  have hwnR : IsUnit (⟨wn, hwnU.1⟩ : P.chart.R) :=
    IsUnit.of_mul_eq_one ⟨_, hwnU.2.2⟩ (Subtype.ext (by simp [mul_inv_cancel₀ hwnU.2.1]))
  refine ⟨Q.βb (Q.completionMap ⟨wn, hwnU.1⟩) * ↑(∏ j, Uu j ^ c j) * Q.completionInclusion (Q.sliceCompletionMap ⟨_, hζ2R⟩) * ↑(∏ i, Wu i ^ (-al' i)),
    (δ - Q.completionInclusion (Q.sliceCompletionMap (Q.sliceChart.u p)) * sg) * ↑ug⁻¹, ?_, ?_, ?_⟩
  · exact ((((hwnR.map Q.completionMap).map Q.βb).mul (Units.isUnit _)).mul ((hζ2U.map Q.sliceCompletionMap).map Q.completionInclusion)).mul
      (Units.isUnit _)
  · have hsub : Q.IsBoundarySmall (N + 1 - D0) sg := Ideal.pow_le_pow_right (by omega) hsg
    exact Ideal.mul_mem_right _ _ (Ideal.sub_mem _ hδ (Ideal.mul_mem_left _ _ hsub))

  have hug' : algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (↑ug) = 1 + algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField sg := by rw [hug, RingHom.map_add, map_one]
  have hBg : fracImageOfChart Q ⟨_, hgNR⟩ = (fracImageOfSliceChart Q wg * Q.completionLaurentMonomial (fun j => (bg j : ℤ))) * (1 + algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField sg) := by
    have e1 : fracImageOfChart Q ⟨_, hgNR⟩ = fracImageOfSliceChart Q ⟨gb, hgbR⟩ * algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (1 + sg) := by
      dsimp only [fracImageOfChart, fracImageOfSliceChart]
      rw [hβg, map_mul]
    rw [e1, hThgb, RingHom.map_add, map_one]
  have hden : (fracImageOfSliceChart Q wg * Q.completionLaurentMonomial (fun j => (bg j : ℤ))) * (1 + algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField sg) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (fracImageOfSliceChart_ne_zero Q hinj hwg.ne_zero) (completionLaurentMonomial_ne_zero Q hX _)) ?_
    rw [← hug']; exact (ug.isUnit.map _).ne_zero
  have hBg0 : fracImageOfChart Q ⟨_, hgNR⟩ ≠ 0 := by rw [hBg]; exact hden
  have hΦg0 : truncatedFlow P.normalizedDerivation P.sliceElement N g ≠ 0 := fun h0 => hBg0 (by
    have e : (⟨_, hgNR⟩ : P.chart.R) = 0 := Subtype.ext h0
    dsimp only [fracImageOfChart]
    rw [e, map_zero, map_zero, map_zero])
  have hBzsE : ∀ j, fracImageOfChart Q ⟨_, zs_mem_chartRing hR1R (.inl j)⟩ =
      algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (U j) * Q.completionLaurentMonomial (fun l => (bj j l : ℤ)) := fun j => by
    dsimp only [fracImageOfChart]
    rw [hBzs j, map_mul, completionLaurentMonomial_natCast']
  have hBzs0 : ∀ j, fracImageOfChart Q ⟨_, zs_mem_chartRing hR1R (.inl j)⟩ ≠ 0 := fun j => by
    rw [hBzsE j]; exact mul_ne_zero ((hU j).map _).ne_zero (completionLaurentMonomial_ne_zero Q hX _)
  have hPU : ∏ j, fracImageOfChart Q ⟨_, zs_mem_chartRing hR1R (.inl j)⟩ ^ c j =
      (∏ j, algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (U j) ^ c j) * Q.completionLaurentMonomial Lc := by
    rw [hLc, ← prod_zpow_completionLaurentMonomial Q hX, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun j _ => by rw [hBzsE j, mul_zpow])
  have hBf : fracImageOfChart Q ⟨_, hfNR⟩ = fracImageOfSliceChart Q (Q.ψ ⟨Q.sliceMap ⟨f, hfR⟩, Q.sliceMap.mem_range_self _⟩) +
      algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField t * (∏ j, algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.sliceBoundaryInCompletion j) ^ Q.scaleExponent j) ^ (N + 1) := by
    have e : Q.βb (Q.completionMap ⟨_, hfNR⟩) = Q.completionInclusion (Q.sliceCompletionMap (Q.ψ ⟨Q.sliceMap ⟨f, hfR⟩, Q.sliceMap.mem_range_self _⟩)) +
        t * (∏ j, Q.sliceBoundaryInCompletion j ^ Q.scaleExponent j) ^ (N + 1) := by rw [ht]; ring
    dsimp only [fracImageOfChart, fracImageOfSliceChart]
    rw [e, RingHom.map_add, map_mul, map_pow, map_prod]; simp only [map_pow]
  have hPWu : algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField ↑(∏ i, Wu i ^ (-al' i)) = ∏ i, fracImageOfSliceChart Q (W i) ^ (-al' i) := by
    rw [Units.coe_prod, map_prod]; exact Finset.prod_congr rfl (fun i _ => by rw [algebraMap_units_zpow', hWu])
  have hPUu : algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField ↑(∏ j, Uu j ^ c j) = ∏ j, algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (U j) ^ c j := by
    rw [Units.coe_prod, map_prod]; exact Finset.prod_congr rfl (fun j _ => by rw [algebraMap_units_zpow', hUu])
  have hXL : (∏ j, algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.sliceBoundaryInCompletion j) ^ L j) =
      Q.completionLaurentMonomial (fun j => (bg j : ℤ)) * Q.completionLaurentMonomial (Q.sliceChart.radiusExponent p) * Q.completionLaurentMonomial Lb := by
    rw [← completionLaurentMonomial_add Q hX, ← completionLaurentMonomial_add Q hX]; rfl
  have hTzw : algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.completionInclusion (Q.sliceCompletionMap (⟨_, hζ2R⟩ * wg))) = fracImageOfSliceChart Q ⟨_, hζ2R⟩ * fracImageOfSliceChart Q wg := by
    simp only [fracImageOfSliceChart, map_mul]
  rw [hXL, map_mul, hTzw, hPWu, map_mul, map_pow, map_prod] at hδeq
  simp only [map_pow] at hδeq
  have hsR : (δ - Q.completionInclusion (Q.sliceCompletionMap (Q.sliceChart.u p)) * sg) * ↑ug⁻¹ * (1 + sg) = δ - Q.completionInclusion (Q.sliceCompletionMap (Q.sliceChart.u p)) * sg := by
    rw [← hug, _root_.mul_assoc, Units.inv_mul, _root_.mul_one]
  have hs := congrArg (algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField) hsR
  simp only [map_mul, RingHom.map_sub, RingHom.map_add, map_one] at hs
  have halgw : algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.βb (Q.completionMap ⟨wn, hwnU.1⟩) * ↑(∏ j, Uu j ^ c j) *
      Q.completionInclusion (Q.sliceCompletionMap ⟨_, hζ2R⟩) * ↑(∏ i, Wu i ^ (-al' i))) =
      fracImageOfChart Q ⟨wn, hwnU.1⟩ * (∏ j, algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (U j) ^ c j) * fracImageOfSliceChart Q ⟨_, hζ2R⟩ *
                      ∏ i, fracImageOfSliceChart Q (W i) ^ (-al' i) := by
    rw [map_mul, map_mul, map_mul, hPUu, hPWu]
  have hrep : k₂ / truncatedFlow P.normalizedDerivation P.sliceElement N g * laurentMonomial D.n al' =
      wn * (∏ j, scaledBoundary P.chart P.boundaryScale (.inl j) ^ c j) * truncatedFlow P.normalizedDerivation P.sliceElement N f * (truncatedFlow P.normalizedDerivation P.sliceElement N g)⁻¹ := by
    rw [hn, hk₂, laurentMonomial_sumElim_zero]; ring
  have hImgF := imgF_mul Q (imgF_mul Q (imgF_mul Q (imgF_fracImageOfChart Q ⟨wn, hwnU.1⟩)
    (imgF_prod Q Finset.univ (fun j => scaledBoundary P.chart P.boundaryScale (.inl j) ^ c j)
      (fun j => fracImageOfChart Q ⟨_, zs_mem_chartRing hR1R (.inl j)⟩ ^ c j)
      (fun j _ => imgF_zpow Q (imgF_fracImageOfChart Q ⟨_, zs_mem_chartRing hR1R (.inl j)⟩) (zs_ne_zero'' hR1 _) (hBzs0 j) _)))
    (imgF_fracImageOfChart Q ⟨_, hfNR⟩)) (imgF_inv Q (imgF_fracImageOfChart Q ⟨_, hgNR⟩) hΦg0 hBg0)
  rw [hrep]
  convert hImgF using 1
  rw [hPU, hBf, hBg, hThψ, halgw, RingHom.map_add, completionLaurentMonomial_add Q hX, completionLaurentMonomial_add Q hX]
  simp only [map_mul, RingHom.map_sub]
  rw [eq_mul_inv_iff_mul_eq₀ hden]
  linear_combination (fracImageOfChart Q ⟨wn, hwnU.1⟩ * (∏ j, algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (U j) ^ c j) * Q.completionLaurentMonomial Lc) * hδeq +
    (fracImageOfChart Q ⟨wn, hwnU.1⟩ * (∏ j, algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (U j) ^ c j) * Q.completionLaurentMonomial Lc *
      (fracImageOfSliceChart Q ⟨_, hζ2R⟩ * fracImageOfSliceChart Q wg * (∏ i, fracImageOfSliceChart Q (W i) ^ (-al' i)) *
        (Q.completionLaurentMonomial (fun j => (bg j : ℤ)) * Q.completionLaurentMonomial (Q.sliceChart.radiusExponent p) * Q.completionLaurentMonomial Lb))) * hs

end

end Foliation.AllRanks.Local.Slicing
