import Foliation.AllRanks.Local.Slicing.LiftsExist
import Foliation.AllRanks.Local.Slicing.LiftApproximation

set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1600000

universe u

namespace Foliation.AllRanks.Local.Slicing

section

open Statement.RationalCharts MvPowerSeries Slicing

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E} {P : SliceChoices D} (Q : SliceLiftChoices P)

section UL

theorem isUnitMulLaurentMonomial_mul (hX : ∀ j, algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.sliceBoundaryInCompletion j) ≠ 0) {x y : Q.ExtendedFractionField} (hx : Q.IsUnitLaurent x) (hy : Q.IsUnitLaurent y) : Q.IsUnitLaurent (x * y) := by
  obtain ⟨w, hw, b, rfl⟩ := hx
  obtain ⟨w', hw', b', rfl⟩ := hy
  exact ⟨w * w', hw.mul hw', b + b', by rw [map_mul, completionLaurentMonomial_add Q hX]; ring⟩

theorem isUnitMulLaurentMonomial_algebraMap_of_isUnit {w : SliceCompletionWithVariable Q.sliceChart} (hw : IsUnit w) : Q.IsUnitLaurent (algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField w) :=
  ⟨w, hw, 0, by simp [SliceLiftChoices.completionLaurentMonomial]⟩

theorem isUnitMulLaurentMonomial_one : Q.IsUnitLaurent 1 := by simpa using isUnitMulLaurentMonomial_algebraMap_of_isUnit Q isUnit_one

theorem isUnitMulLaurentMonomial_completionLaurentMonomial (b : Fin Q.sliceChart.r → ℤ) : Q.IsUnitLaurent (Q.completionLaurentMonomial b) := ⟨1, isUnit_one, b, by simp⟩

theorem isUnitMulLaurentMonomial_inv {x : Q.ExtendedFractionField} (hx : Q.IsUnitLaurent x) : Q.IsUnitLaurent x⁻¹ := by
  obtain ⟨w, hw, b, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hw
  refine ⟨↑v⁻¹, Units.isUnit _, -b, ?_⟩
  have hv : algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (v : SliceCompletionWithVariable Q.sliceChart) * algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (↑v⁻¹ : SliceCompletionWithVariable Q.sliceChart) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  rw [mul_inv, (eq_inv_of_mul_eq_one_right hv).symm, completionLaurentMonomial_neg]

theorem isUnitMulLaurentMonomial_pow (hX : ∀ j, algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.sliceBoundaryInCompletion j) ≠ 0) {x : Q.ExtendedFractionField} (hx : Q.IsUnitLaurent x) (m : ℕ) : Q.IsUnitLaurent (x ^ m) := by
  induction m with
  | zero => rw [pow_zero]; exact isUnitMulLaurentMonomial_one Q
  | succ m ih => rw [pow_succ]; exact isUnitMulLaurentMonomial_mul Q hX ih hx

theorem isUnitMulLaurentMonomial_zpow (hX : ∀ j, algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.sliceBoundaryInCompletion j) ≠ 0) {x : Q.ExtendedFractionField} (hx : Q.IsUnitLaurent x) (m : ℤ) : Q.IsUnitLaurent (x ^ m) := by
  cases m with
  | ofNat m => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact isUnitMulLaurentMonomial_pow Q hX hx m
  | negSucc m => rw [zpow_negSucc]; exact isUnitMulLaurentMonomial_inv Q (isUnitMulLaurentMonomial_pow Q hX hx (m + 1))

theorem isUnitMulLaurentMonomial_prod (hX : ∀ j, algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.sliceBoundaryInCompletion j) ≠ 0) {ι : Type*} (s : Finset ι) (f : ι → Q.ExtendedFractionField) (h : ∀ i ∈ s, Q.IsUnitLaurent (f i)) :
    Q.IsUnitLaurent (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact isUnitMulLaurentMonomial_one Q
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isUnitMulLaurentMonomial_mul Q hX (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end UL

theorem sliceBoundaryInCompletion_algebraMap_ne_zero {n ρ : ℕ} (hQ : Q.IsAdmissible n ρ) : ∀ j, algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.sliceBoundaryInCompletion j) ≠ 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hcmpH, hincl, -⟩ := hQ
  intro j h0
  exact sliceBoundaryInCompletion_ne_zero Q hcmpH hincl j ((IsFractionRing.to_map_eq_zero_iff).mp h0)

theorem bz_ne_zero {n ρ : ℕ} (hQ : Q.IsAdmissible n ρ) {z : P.chart.R} (hz : (z : E) ≠ 0) : fracImageOfChart Q z ≠ 0 := by
  have hinj := extendedCompletion_comp_completionMap_injective Q hQ
  intro h0
  rw [IsFractionRing.to_map_eq_zero_iff] at h0
  apply hz
  have : (Q.βb.comp Q.completionMap) z = (Q.βb.comp Q.completionMap) 0 := by simpa using h0
  rw [hinj this]; rfl

theorem exists_isFractionImage_div {n ρ : ℕ} (hQ : Q.IsAdmissible n ρ) (a b : P.chart.R) : ∃ x, Q.IsFractionImage ((a : E) / (b : E)) x := by
  by_cases hb : (b : E) = 0
  · refine ⟨0, 0, 1, by simp, by rw [hb, div_zero]; simp, by simp⟩
  · refine ⟨fracImageOfChart Q a / fracImageOfChart Q b, a, b, hb, rfl, ?_⟩
    rw [mul_div_cancel₀ _ (bz_ne_zero Q hQ hb)]

theorem bz_isUnitMulLaurentMonomial_of_isUnit {w : P.chart.R} (hw : IsUnit w) : Q.IsUnitLaurent (fracImageOfChart Q w) :=
  isUnitMulLaurentMonomial_algebraMap_of_isUnit Q ((hw.map Q.completionMap).map Q.βb)

theorem bz_scaledBoundary_isUnitMulLaurentMonomial {n ρ : ℕ} (hQ : Q.IsAdmissible n ρ) (j : Fin P.chart.r) (h : scaledBoundary P.chart P.boundaryScale (.inl j) ∈ P.chart.R) :
    Q.IsUnitLaurent (fracImageOfChart Q ⟨_, h⟩) := by
  have hR1R := hQ.1.2.2.2.1
  obtain ⟨U, bj, hU, he⟩ := completion_zs_eq_unit_mul_completionMonomial Q hQ hR1R j
  refine ⟨U, hU, fun l => (bj l : ℤ), ?_⟩
  show algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.βb (Q.completionMap ⟨_, zs_mem_chartRing hR1R _⟩)) = _
  rw [he, map_mul, completionLaurentMonomial_natCast']

theorem bz_sliceElement_eq {n ρ : ℕ} (hQ : Q.IsAdmissible n ρ) : ∃ h : P.sliceElement ∈ P.chart.R,
    fracImageOfChart Q ⟨P.sliceElement, h⟩ = Q.completionLaurentMonomial (fun j => (Q.scaleExponent j : ℤ)) * algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (MvPowerSeries.X none) := by
  obtain ⟨-, -, -, -, -, huth, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hβu, -⟩ := hQ
  obtain ⟨h, hc⟩ := huth
  refine ⟨h, ?_⟩
  show algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.βb (Q.completionMap ⟨P.sliceElement, h⟩)) = _
  rw [hc, hβu, map_mul, completionLaurentMonomial_natCast']
  congr 2
  unfold sliceScaleMonomial SliceLiftChoices.completionMonomial SliceLiftChoices.sliceBoundaryInCompletion
  rw [map_prod, map_prod]; simp only [map_pow]

theorem bz_scaledBoundary_inr_eq {n ρ : ℕ} (hQ : Q.IsAdmissible n ρ) (i : Fin D.numBoundary) (h : scaledBoundary P.chart P.boundaryScale (.inr i) ∈ P.chart.R) :
    ∃ (U : SliceCompletionWithVariable Q.sliceChart) (b : Fin Q.sliceChart.r → ℤ), IsUnit U ∧
      fracImageOfChart Q ⟨_, h⟩ = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField U * Q.completionLaurentMonomial b * fracImageOfSliceChart Q (Q.sliceChart.boundaryParam i) := by
  have hQ' := hQ
  have hX := sliceBoundaryInCompletion_algebraMap_ne_zero Q hQ
  obtain ⟨hP, -, -, hcmp, hVh, huth, -, -, -, -, -, hRat, -, -, -, h1c, -, -, hPsi, -, -, -, -, hcmpH, hincl, -, hβΦ,
    -⟩ := hQ'
  obtain ⟨hS, hP1, hR1, hR1R, hComp, hSlE⟩ := hP
  have h5 := derivationAndFlowOnCompletion_holds k Ω n ρ E D P.chart P.derivation P.degree P.scalingExponent P.sliceCoordinate P.affineRing hS hP1 P.gradingLattice P.gradingExponent P.boundaryScale hR1 hR1R hComp P.sliceCoefficient P.sliceExponent hSlE
  obtain ⟨hi, -, hiii, -⟩ := (h5.2.2.2 Q.completionMap hcmp).2 Q.completedDerivation hVh Q.completedSliceElement huth
  have hN1 : 0 < P.gradingExponent := hR1.1
  have hinj : Function.Injective (fun z : Q.sliceChart.R => Q.completionInclusion (Q.sliceCompletionMap z)) :=
    (injective_of_renameSome Q.completionInclusion hincl.1 hincl.2.1 hincl.2.2).comp (completion_injective_of_isHenselizationAtOrigin hRat.1.isHenselizationAtOrigin hcmpH)
  have hxp : ∀ j, ((Q.sliceChart.monomialParam j : Q.sliceChart.R) : Q.sliceAmbient) ≠ 0 := fun j h0 => by
    apply hRat.2.1.2.2.2.1 j
    have : Q.sliceChart.monomialParam j = 0 := Subtype.ext h0
    rw [this, map_zero]
  obtain ⟨zsR, hzsR⟩ : ∃ z : P.chart.R, z = ⟨scaledBoundary P.chart P.boundaryScale (.inr i), h⟩ := ⟨_, rfl⟩
  rw [← hzsR]
  obtain ⟨epR, hepR⟩ : ∃ z : P.chart.R, z = ⟨P.boundaryScale (.inr i), hR1R.1 _⟩ := ⟨_, rfl⟩
  have hepU : IsUnit epR := hepR ▸ ep_isUnit hS.isOfRationalType.2.1.2.1 hR1 hR1R _
  have hzs : zsR = epR * P.chart.boundaryParam i := by rw [hzsR, hepR]; exact Subtype.ext rfl
  have hcx : Q.completionMap (P.chart.boundaryParam i) = X (.inr (.inl i)) := hcmp.2 (.inr (.inl i))
  obtain ⟨wv, hwv, -, hΦX⟩ := hiii (.inr (.inl i)) (Or.inr ⟨i, rfl⟩)
  have hΦzs : completionFlow Q.completedDerivation Q.completedSliceElement (Q.completionMap zsR) = completionFlow Q.completedDerivation Q.completedSliceElement (Q.completionMap epR) * (wv * X (.inr (.inl i))) := by
    rw [hzs, map_mul, hi.2.1, hcx, hΦX]
  have hΦu : IsUnit (completionFlow Q.completedDerivation Q.completedSliceElement (Q.completionMap epR)) := by
    refine IsUnit.of_mul_eq_one (completionFlow Q.completedDerivation Q.completedSliceElement (Q.completionMap ↑hepU.unit⁻¹)) ?_
    rw [← hi.2.1, ← map_mul, IsUnit.mul_val_inv, map_one, hi.2.2.1]
  have hzsO : (zsR : E) ∈ scaledBoundaryNormalization P.chart P.boundaryScale := by rw [hzsR]; exact zs_mem_scaledBoundaryNormalization' hR1R _
  have hψ := sliceChartHom_eq_sliceAut_of_mem_scaledBoundaryNormalization Q hPsi zsR hzsO
  obtain ⟨ζ, hζ, hgz⟩ := exists_rootOfUnity_sliceAut_zb Q hR1 hR1R (.inr i)
  obtain ⟨hζR, hζU⟩ := rootOfUnity_isUnit_sliceChart Q hRat hN1 ζ hζ
  obtain ⟨w1, hw1, b1, hzbeq⟩ := h1c i
  have hzbj : Q.sliceMap zsR = P.sliceScaledBoundary Q.sliceMap (.inr i) := by rw [zb_eq_sliceHom_zs Q.sliceMap hR1R, hzsR]

  set Ψ : Q.sliceChart.R := Q.ψ ⟨Q.sliceMap zsR, Q.sliceMap.mem_range_self zsR⟩ with hΨ
  have hΨe : (Ψ : Q.sliceAmbient) = ζ * ((w1 : Q.sliceAmbient) * Q.sliceChart.laurentMonomial b1 * (Q.sliceChart.boundaryParam i : Q.sliceAmbient)) := by
    rw [hΨ, hψ, hzbj, hgz, hzbeq]
  have hImg1 : Q.IsSliceFractionImage (Ψ : Q.sliceAmbient) (fracImageOfSliceChart Q ⟨ζ, hζR⟩ * (fracImageOfSliceChart Q w1 * Q.completionLaurentMonomial b1 * fracImageOfSliceChart Q (Q.sliceChart.boundaryParam i))) := by
    rw [hΨe]
    exact isSliceFractionImage_mul Q (isSliceFractionImage_fracImageOfSliceChart Q ⟨ζ, hζR⟩)
      (isSliceFractionImage_mul Q (isSliceFractionImage_mul Q (isSliceFractionImage_fracImageOfSliceChart Q w1) (isSliceFractionImage_laurentMonomial Q hxp hX b1)) (isSliceFractionImage_fracImageOfSliceChart Q _))
  have hThΨ := isSliceFractionImage_unique Q hinj (isSliceFractionImage_fracImageOfSliceChart Q Ψ) hImg1
  have hβX : Q.βb (completionFlow Q.completedDerivation Q.completedSliceElement (Q.completionMap zsR)) = Q.completionInclusion (Q.sliceCompletionMap Ψ) := hβΦ zsR
  rw [hΦzs, map_mul, map_mul] at hβX
  have hA1 : IsUnit (Q.βb (completionFlow Q.completedDerivation Q.completedSliceElement (Q.completionMap epR))) := hΦu.map Q.βb
  have hA2 : IsUnit (Q.βb wv) := hwv.map Q.βb

  have hRb : Q.βb (Q.completionMap zsR) * (Q.βb (completionFlow Q.completedDerivation Q.completedSliceElement (Q.completionMap epR)) * Q.βb wv) =
      Q.βb (Q.completionMap epR) * Q.completionInclusion (Q.sliceCompletionMap Ψ) := by
    rw [hzs, map_mul, map_mul, hcx, ← hβX]; ring
  set U0 : SliceCompletionWithVariable Q.sliceChart := Q.βb (Q.completionMap epR) * ↑hA1.unit⁻¹ * ↑hA2.unit⁻¹ with hU0
  have hU0u : IsUnit U0 := (((hepU.map Q.completionMap).map Q.βb).mul (Units.isUnit _)).mul (Units.isUnit _)
  have hzsU : Q.βb (Q.completionMap zsR) = U0 * Q.completionInclusion (Q.sliceCompletionMap Ψ) := by
    have hinv1 : Q.βb (completionFlow Q.completedDerivation Q.completedSliceElement (Q.completionMap epR)) * ↑hA1.unit⁻¹ = 1 := hA1.mul_val_inv
    have hinv2 : Q.βb wv * ↑hA2.unit⁻¹ = 1 := hA2.mul_val_inv
    rw [hU0]
    linear_combination (-(Q.βb (Q.completionMap zsR))) * hinv1 -
      (Q.βb (Q.completionMap zsR) * Q.βb (completionFlow Q.completedDerivation Q.completedSliceElement (Q.completionMap epR)) * ↑hA1.unit⁻¹) * hinv2 +
      (↑hA1.unit⁻¹ * ↑hA2.unit⁻¹) * hRb
  refine ⟨U0 * Q.completionInclusion (Q.sliceCompletionMap (⟨ζ, hζR⟩ * w1)), b1, hU0u.mul (((hζU.mul hw1).map Q.sliceCompletionMap).map Q.completionInclusion), ?_⟩
  show algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.βb (Q.completionMap zsR)) = _
  rw [hzsU, map_mul]
  have e1 : algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.completionInclusion (Q.sliceCompletionMap Ψ)) = fracImageOfSliceChart Q Ψ := rfl
  rw [e1, hThΨ]
  simp only [fracImageOfSliceChart, map_mul]
  ring

theorem exists_isFractionImage_boundaryRoot {n ρ : ℕ} (hQ : Q.IsAdmissible n ρ) (i : Fin D.numBoundary) :
    ∃ (bσ : Fin Q.sliceChart.r → ℤ) (w : SliceCompletionWithVariable Q.sliceChart), IsUnit w ∧ ∃ x : Q.ExtendedFractionField, Q.IsFractionImage (D.n i) x ∧
      x = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (w * Q.completionInclusion (Q.sliceCompletionMap (Q.sliceChart.boundaryParam i))) * Q.completionLaurentMonomial bσ := by
  classical
  have hX := sliceBoundaryInCompletion_algebraMap_ne_zero Q hQ
  have hP := hQ.1
  have hzsR := zs_mem_R P hP
  have hzs0 := zs_ne_zero' P hP
  obtain ⟨wn, hwn, -, hn⟩ := hP.2.2.2.2.1.1 i
  have hwnR : IsUnit (⟨wn, hwn.1⟩ : P.chart.R) :=
    IsUnit.of_mul_eq_one ⟨_, hwn.2.2⟩ (Subtype.ext (by simp [mul_inv_cancel₀ hwn.2.1]))
  set x := fracImageOfChart Q ⟨wn, hwn.1⟩ * ∏ b, fracImageOfChart Q ⟨_, hzsR b⟩ ^ boundaryExponent P.chart i b with hx
  have hImg : Q.IsFractionImage (D.n i) x := by
    rw [hn]
    exact imgF_mul Q (imgF_fracImageOfChart Q ⟨wn, hwn.1⟩) (imgF_prod Q _ _ _ fun b _ =>
      imgF_zpow Q (imgF_fracImageOfChart Q ⟨_, hzsR b⟩) (hzs0 b) (bz_ne_zero Q hQ (hzs0 b)) _)
  have hsplit : x = (fracImageOfChart Q ⟨wn, hwn.1⟩ * ∏ j, fracImageOfChart Q ⟨_, hzsR (.inl j)⟩ ^ P.chart.boundaryExponent i j) *
      fracImageOfChart Q ⟨_, hzsR (.inr i)⟩ := by
    rw [hx, Fintype.prod_sum_type]
    have h1 : ∏ l, fracImageOfChart Q ⟨_, hzsR (.inr l)⟩ ^ boundaryExponent P.chart i (.inr l) = fracImageOfChart Q ⟨_, hzsR (.inr i)⟩ := by
      rw [Finset.prod_eq_single i]
      · simp [boundaryExponent]
      · intro l _ hl; simp [boundaryExponent, hl]
      · intro h; exact absurd (Finset.mem_univ i) h
    have h2 : ∏ j, fracImageOfChart Q ⟨_, hzsR (.inl j)⟩ ^ boundaryExponent P.chart i (.inl j) = ∏ j, fracImageOfChart Q ⟨_, hzsR (.inl j)⟩ ^ P.chart.boundaryExponent i j := rfl
    rw [h1, h2]; ring
  have hUL : Q.IsUnitLaurent (fracImageOfChart Q ⟨wn, hwn.1⟩ * ∏ j, fracImageOfChart Q ⟨_, hzsR (.inl j)⟩ ^ P.chart.boundaryExponent i j) :=
    isUnitMulLaurentMonomial_mul Q hX (bz_isUnitMulLaurentMonomial_of_isUnit Q hwnR) (isUnitMulLaurentMonomial_prod Q hX _ _ fun j _ => isUnitMulLaurentMonomial_zpow Q hX (bz_scaledBoundary_isUnitMulLaurentMonomial Q hQ j _) _)
  obtain ⟨w0, hw0, b0, h0⟩ := hUL
  obtain ⟨U, b', hU, hσ⟩ := bz_scaledBoundary_inr_eq Q hQ i (hzsR (.inr i))
  refine ⟨b0 + b', w0 * U, hw0.mul hU, x, hImg, ?_⟩
  rw [hsplit, h0, hσ, map_mul, map_mul, completionLaurentMonomial_add Q hX]
  simp only [fracImageOfSliceChart]
  ring

theorem exists_isFractionImage_sliceElement_mul {n ρ : ℕ} (hQ : Q.IsAdmissible n ρ) {F : E} {xF : Q.ExtendedFractionField} (hF : Q.IsFractionImage F xF) (hUL : Q.IsUnitLaurent xF) :
    ∃ (b1 : Fin Q.sliceChart.r → ℤ) (w : SliceCompletionWithVariable Q.sliceChart), IsUnit w ∧ ∃ x : Q.ExtendedFractionField, Q.IsFractionImage (P.sliceElement * F) x ∧
      x = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField w * Q.completionLaurentMonomial b1 * algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (MvPowerSeries.X none) := by
  have hX := sliceBoundaryInCompletion_algebraMap_ne_zero Q hQ
  obtain ⟨hut, hBut⟩ := bz_sliceElement_eq Q hQ
  obtain ⟨w, hw, b, rfl⟩ := hUL
  refine ⟨(fun j => (Q.scaleExponent j : ℤ)) + b, w, hw, _, imgF_mul Q (imgF_fracImageOfChart Q ⟨P.sliceElement, hut⟩) hF, ?_⟩
  rw [hBut, completionLaurentMonomial_add Q hX]; ring

open Classical in
theorem exists_isFractionImage_liftedSliceVariable {n ρ : ℕ} (hQ : Q.IsAdmissible n ρ) :
    ∃ (b1 : Fin Q.sliceChart.r → ℤ) (w : SliceCompletionWithVariable Q.sliceChart), IsUnit w ∧ ∃ x : Q.ExtendedFractionField,
      Q.IsFractionImage (if P.chart.center P.sliceCoordinate = 0 then P.chart.y P.sliceCoordinate else P.sliceCoefficient) x ∧
      x = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField w * Q.completionLaurentMonomial b1 * algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (MvPowerSeries.X none) := by
  classical
  have hX := sliceBoundaryInCompletion_algebraMap_ne_zero Q hQ
  have hP := hQ.1
  have hzsR := zs_mem_R P hP
  have hzs0 := zs_ne_zero' P hP
  obtain ⟨hS, hP1, hR1, hR1R, hComp, hSlE⟩ := hP
  by_cases ha : P.chart.center P.sliceCoordinate = 0
  · rw [if_pos ha]

    obtain ⟨w, hw, hwu⟩ := hSlE.2.2.1
    have hy : P.chart.y P.sliceCoordinate = ((P.chart.u P.sliceCoordinate : P.chart.R) : E) * P.chart.laurentMonomial (P.chart.radiusExponent P.sliceCoordinate) := by
      have := (hS.isOfRationalType.2.2.1 P.sliceCoordinate).1; rw [ha, sub_zero] at this; exact this.symm
    have hu : ((P.chart.u P.sliceCoordinate : P.chart.R) : E) = P.sliceElement * w⁻¹ := by
      have : P.sliceElement = w * ((P.chart.u P.sliceCoordinate : P.chart.R) : E) := hwu
      rw [this]; field_simp [hw.2.1]
    have hwR : IsUnit (⟨w, hw.1⟩ : P.chart.R) :=
      IsUnit.of_mul_eq_one ⟨_, hw.2.2⟩ (Subtype.ext (by simp [mul_inv_cancel₀ hw.2.1]))
    have hxp0 : ∀ j, ((P.chart.monomialParam j : P.chart.R) : E) ≠ 0 := fun j h0 => hzs0 (.inl j) (by
      show P.boundaryScale (.inl j) * ((P.chart.monomialParam j : P.chart.R) : E) = 0; rw [h0, MulZeroClass.mul_zero])
    have hBxp : ∀ j, Q.IsUnitLaurent (fracImageOfChart Q (P.chart.monomialParam j)) := by
      intro j
      have hepU := ep_isUnit hS.isOfRationalType.2.1.2.1 hR1 hR1R (.inl j)
      have hzsj : (⟨_, hzsR (.inl j)⟩ : P.chart.R) = ⟨P.boundaryScale (.inl j), hR1R.1 _⟩ * P.chart.monomialParam j := Subtype.ext rfl
      have he : fracImageOfChart Q (P.chart.monomialParam j) = fracImageOfChart Q ⟨_, hzsR (.inl j)⟩ * (fracImageOfChart Q ⟨P.boundaryScale (.inl j), hR1R.1 _⟩)⁻¹ := by
        have hne : fracImageOfChart Q ⟨P.boundaryScale (.inl j), hR1R.1 _⟩ ≠ 0 := (bz_isUnitMulLaurentMonomial_of_isUnit Q hepU).elim fun w' hw' => by
          obtain ⟨hw'u, b, hb⟩ := hw'
          rw [hb]; exact mul_ne_zero ((hw'u.map _).ne_zero) (completionLaurentMonomial_ne_zero Q hX b)
        rw [hzsj]
        simp only [fracImageOfChart, map_mul]
        field_simp
      rw [he]
      exact isUnitMulLaurentMonomial_mul Q hX (bz_scaledBoundary_isUnitMulLaurentMonomial Q hQ j _) (isUnitMulLaurentMonomial_inv Q (bz_isUnitMulLaurentMonomial_of_isUnit Q hepU))
    have hwne : fracImageOfChart Q ⟨w, hw.1⟩ ≠ 0 := bz_ne_zero Q hQ hw.2.1
    have hF : Q.IsFractionImage (w⁻¹ * P.chart.laurentMonomial (P.chart.radiusExponent P.sliceCoordinate))
        ((fracImageOfChart Q ⟨w, hw.1⟩)⁻¹ * ∏ j, fracImageOfChart Q (P.chart.monomialParam j) ^ P.chart.radiusExponent P.sliceCoordinate j) :=
      imgF_mul Q (imgF_inv Q (imgF_fracImageOfChart Q ⟨w, hw.1⟩) hw.2.1 hwne)
        (imgF_prod Q _ _ _ fun j _ => imgF_zpow Q (imgF_fracImageOfChart Q (P.chart.monomialParam j)) (hxp0 j) (bz_ne_zero Q hQ (hxp0 j)) _)
    have hUL : Q.IsUnitLaurent ((fracImageOfChart Q ⟨w, hw.1⟩)⁻¹ * ∏ j, fracImageOfChart Q (P.chart.monomialParam j) ^ P.chart.radiusExponent P.sliceCoordinate j) :=
      isUnitMulLaurentMonomial_mul Q hX (isUnitMulLaurentMonomial_inv Q (bz_isUnitMulLaurentMonomial_of_isUnit Q hwR)) (isUnitMulLaurentMonomial_prod Q hX _ _ fun j _ => isUnitMulLaurentMonomial_zpow Q hX (hBxp j) _)
    obtain ⟨b1, w1, hw1, x, hxI, hxe⟩ := exists_isFractionImage_sliceElement_mul Q hQ hF hUL
    refine ⟨b1, w1, hw1, x, ?_, hxe⟩
    rw [hy, hu]
    convert hxI using 1
    ring
  · rw [if_neg ha]
    have hc1 := hSlE.2.2.2.2.2 ha
    have hk : P.sliceCoefficient = P.sliceElement * laurentMonomial (scaledBoundary P.chart P.boundaryScale) (-P.sliceExponent) := by
      unfold SliceChoices.sliceElement
      rw [_root_.mul_assoc, ← laurentMonomial_add hzs0, add_neg_cancel]
      simp [laurentMonomial]
    have hF : Q.IsFractionImage (laurentMonomial (scaledBoundary P.chart P.boundaryScale) (-P.sliceExponent)) (∏ b, fracImageOfChart Q ⟨_, hzsR b⟩ ^ (-P.sliceExponent) b) :=
      imgF_prod Q _ _ _ fun b _ => imgF_zpow Q (imgF_fracImageOfChart Q ⟨_, hzsR b⟩) (hzs0 b) (bz_ne_zero Q hQ (hzs0 b)) _
    have hUL : Q.IsUnitLaurent (∏ b, fracImageOfChart Q ⟨_, hzsR b⟩ ^ (-P.sliceExponent) b) := by
      rw [Fintype.prod_sum_type]
      refine isUnitMulLaurentMonomial_mul Q hX (isUnitMulLaurentMonomial_prod Q hX _ _ fun j _ => isUnitMulLaurentMonomial_zpow Q hX (bz_scaledBoundary_isUnitMulLaurentMonomial Q hQ j _) _) ?_
      have : ∏ l, fracImageOfChart Q ⟨_, hzsR (.inr l)⟩ ^ (-P.sliceExponent) (.inr l) = 1 :=
        Finset.prod_eq_one fun l _ => by rw [Pi.neg_apply, hc1 l, neg_zero, zpow_zero]
      rw [this]; exact isUnitMulLaurentMonomial_one Q
    obtain ⟨b1, w1, hw1, x, hxI, hxe⟩ := exists_isFractionImage_sliceElement_mul Q hQ hF hUL
    exact ⟨b1, w1, hw1, x, hk ▸ hxI, hxe⟩

end

end Foliation.AllRanks.Local.Slicing
