import Foliation.AllRanks.Local.Slicing.UnitLaurentCalculus
import Foliation.AllRanks.Local.TowerCharts.MonomialMatrixInvertible

set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1600000

universe u

namespace Foliation.AllRanks.Local.Slicing

section

open Statement.RationalCharts MvPowerSeries Slicing

theorem exists_pow_eq_one_add_of_mem_span_prod {σ : Type*} [Fintype σ] {κ : Type*} [Field κ] [CharZero κ] {r : ℕ} (xv : Fin r → σ)
    (hr : 0 < r) {d M : ℕ} (hd : 0 < d) (hM : 1 ≤ M) {s : MvPowerSeries σ κ}
    (hs : s ∈ Ideal.span {∏ j, (X (xv j) : MvPowerSeries σ κ)} ^ M) :
    ∃ t ∈ Ideal.span {∏ j, (X (xv j) : MvPowerSeries σ κ)} ^ M, (1 + t) ^ d = 1 + s := by
  set h : MvPowerSeries σ κ := (d : MvPowerSeries σ κ) with hhdef
  have hu : IsUnit h := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, hhdef, map_natCast]
    exact (Nat.cast_ne_zero.mpr hd.ne').isUnit
  obtain ⟨v, hv⟩ := hu
  have hdiv : ∀ m, 0 ≤ m → ∀ ρ ∈ Ideal.span {∏ j, (X (xv j) : MvPowerSeries σ κ)} ^ m,
      ∃ ρ' ∈ Ideal.span {∏ j, (X (xv j) : MvPowerSeries σ κ)} ^ (m - 0), ρ = h * ρ' := fun m _ ρ hρ =>
    ⟨↑v⁻¹ * ρ, by rw [Nat.sub_zero]; exact Ideal.mul_mem_left _ _ hρ,
      by rw [← _root_.mul_assoc, ← hv, Units.mul_inv, _root_.one_mul]⟩
  have hcoef : ∀ i, (Polynomial.X ^ d - Polynomial.C (1 + s) : Polynomial (MvPowerSeries σ κ)).coeff i -
      (Polynomial.X ^ d - Polynomial.C 1 : Polynomial (MvPowerSeries σ κ)).coeff i ∈
      Ideal.span {∏ j, (X (xv j) : MvPowerSeries σ κ)} ^ M := by
    intro i
    rw [Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_C, Polynomial.coeff_C]
    split_ifs
    · rw [show (Polynomial.X ^ d : Polynomial (MvPowerSeries σ κ)).coeff i - (1 + s) -
        ((Polynomial.X ^ d : Polynomial (MvPowerSeries σ κ)).coeff i - 1) = -s by ring]
      exact neg_mem hs
    · simp
  have hhh : (Polynomial.derivative (Polynomial.X ^ d - Polynomial.C (1 : MvPowerSeries σ κ))).eval 1 = h := by
    simp [hhdef, Polynomial.derivative_X_pow]
  obtain ⟨z, hz, hfz, -⟩ := exists_unique_root_of_coeff_close_newton xv hr (Polynomial.X ^ d - Polynomial.C (1 + s))
    (Polynomial.X ^ d - Polynomial.C 1) 1 h 0 M (by simp) hhh hdiv (by omega) hcoef
  refine ⟨h * z, Ideal.mul_mem_left _ _ (by simpa using hz), ?_⟩
  have := hfz
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at this
  linear_combination this

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E} {P : SliceChoices D} (Q : SliceLiftChoices P)

theorem isLiftedBoundaryParams_mono {xt xtt : Fin Q.sliceChart.r → Q.ExtendedFractionField} {m m' : ℕ} (h : Q.IsLiftedBoundaryParams xt m xtt) (hm : m' ≤ m) :
    Q.IsLiftedBoundaryParams xt m' xtt := fun i =>
  ⟨(h i).1, let ⟨s, hs, he⟩ := (h i).2; ⟨s, Ideal.pow_le_pow_right hm hs, he⟩⟩

theorem sliceChart_boundary_rank_pos {n ρ : ℕ} (hQ : Q.IsAdmissible n ρ) : 0 < Q.sliceChart.r := by
  obtain ⟨-, -, -, -, -, -, -, -, hMP, -, -, -, -, -, -, -, -, -, -, -, -, -, hbeV, -⟩ := hQ
  by_contra h0
  have h0' : Q.sliceChart.r = 0 := by omega
  haveI : IsEmpty (Fin Q.sliceChart.r) := by rw [h0']; exact Fin.isEmpty'
  have hm : sliceScaleMonomial Q.sliceChart Q.scaleExponent = 1 := by unfold sliceScaleMonomial; simp
  have he0 : 0 < Q.sliceValue := hMP.2.2.2.2.2.2.2.2.1
  rw [hm, map_one] at hbeV
  simp [Curves.Local.Derivations.addValReal] at hbeV
  linarith

theorem exists_isLiftedBoundaryParams {n ρ : ℕ} (hQ : Q.IsAdmissible n ρ) (xf xg : Fin Q.sliceChart.r → E)
    (hx : ∀ j, Q.IsDegreeZeroLift (Q.sliceChart.x j) (xf j) (xg j)) :
    ∃ Dx : ℕ, ∀ N, Dx ≤ N → ∃ xt xtt : Fin Q.sliceChart.r → Q.ExtendedFractionField,
      (∀ j, Q.IsFractionImage (truncatedFlow P.normalizedDerivation P.sliceElement N (xf j) / truncatedFlow P.normalizedDerivation P.sliceElement N (xg j)) (xt j)) ∧ Q.IsLiftedBoundaryParams xt (N + 1 - Dx) xtt := by
  classical
  have hQ' := hQ
  have hX := sliceBoundaryInCompletion_algebraMap_ne_zero Q hQ
  have hr := sliceChart_boundary_rank_pos Q hQ
  obtain ⟨hP, -, -, -, -, -, -, -, hMP, hVal, -, hRat, -, -, -, -, -, -, -, -, -, -, hbeV, hcmpH, hincl, -⟩ := hQ'
  have hinj : Function.Injective (fun z : Q.sliceChart.R => Q.completionInclusion (Q.sliceCompletionMap z)) :=
    (injective_of_renameSome Q.completionInclusion hincl.1 hincl.2.1 hincl.2.2).comp (completion_injective_of_isHenselizationAtOrigin hRat.1.isHenselizationAtOrigin hcmpH)
  have hfac : ∀ j, ∃ (fb gb : Q.sliceAmbient) (hfbR : fb ∈ Q.sliceChart.R) (hgbR : gb ∈ Q.sliceChart.R) (bf bg : Fin Q.sliceChart.r → ℕ),
      gb ≠ 0 ∧ Q.sliceChart.x j = fb / gb ∧
      (∀ N, (∀ l, bg l ≤ N ∧ bf l ≤ N) → ∃ s, Q.IsBoundarySmall (N + 1 - max (Finset.univ.sup bf) (Finset.univ.sup bg)) s ∧
        ∀ x : Q.ExtendedFractionField, Q.IsSliceFractionImage (fb / gb) x →
          Q.IsFractionImage (truncatedFlow P.normalizedDerivation P.sliceElement N (xf j) / truncatedFlow P.normalizedDerivation P.sliceElement N (xg j)) (x * algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (1 + s))) := by
    intro j
    obtain ⟨fb, gb, hfbA, hgbA, hgb0, hgbU, hxe, hf, hg, hjf, hjg⟩ := hx j
    have hfU : Q.sliceChart.IsUnitMulMonomial fb :=
      (TowerCharts.mem_A_of_x_eq_div hVal.toIsValidWithoutGoodOrDensity hRat j hxe (isIntegral_subalgebra_of_mem _ hfbA) hgbA hgb0 hgbU).2
    obtain ⟨wf, hwf, bf, hfe⟩ := hfU
    obtain ⟨wg, hwg, bg, hge⟩ := hgbU
    have hfbR : fb ∈ Q.sliceChart.R := by
      rw [hfe]; exact Q.sliceChart.R.mul_mem wf.2 (Q.sliceChart.R.prod_mem fun l _ => Q.sliceChart.R.pow_mem (Q.sliceChart.monomialParam l).2 _)
    have hgbR : gb ∈ Q.sliceChart.R := by
      rw [hge]; exact Q.sliceChart.R.mul_mem wg.2 (Q.sliceChart.R.prod_mem fun l _ => Q.sliceChart.R.pow_mem (Q.sliceChart.monomialParam l).2 _)
    have h9 := ((sliceChartDegreeZeroApprox k Ω n ρ E D P Q hQ fb gb hfbR hgbR hfbA hgbA hgb0 ⟨wg, hwg, bg, hge⟩ (xf j) (xg j)
      hf hg hjf hjg).2.2 wg bg hwg hge).2 wf bf hwf hfe
    exact ⟨fb, gb, hfbR, hgbR, bf, bg, hgb0, hxe, h9⟩
  choose fb gb hfbR hgbR bf bg hgb0 hxe h9 using hfac
  set C : Fin Q.sliceChart.r → ℕ := fun j => max (Finset.univ.sup (bf j)) (Finset.univ.sup (bg j)) with hC
  refine ⟨Finset.univ.sup C, fun N hN => ?_⟩
  have hCj : ∀ j, C j ≤ N := fun j => le_trans (Finset.le_sup (f := C) (Finset.mem_univ j)) hN
  have hbN : ∀ j l, bg j l ≤ N ∧ bf j l ≤ N := fun j l =>
    ⟨le_trans (le_trans (Finset.le_sup (f := bg j) (Finset.mem_univ l)) (le_max_right _ _)) (hCj j),
      le_trans (le_trans (Finset.le_sup (f := bf j) (Finset.mem_univ l)) (le_max_left _ _)) (hCj j)⟩
  choose s hs himg using fun j => h9 j N (hbN j)
  have hxj0 : ∀ j, Q.sliceChart.x j ≠ 0 := fun j => (hRat.2.1.1 j).2
  have hTg0 : ∀ j, fracImageOfSliceChart Q ⟨gb j, hgbR j⟩ ≠ 0 := fun j =>
    fracImageOfSliceChart_ne_zero Q hinj (fun h => hgb0 j (congrArg Subtype.val h))
  have hTf0 : ∀ j, fracImageOfSliceChart Q ⟨fb j, hfbR j⟩ ≠ 0 := fun j =>
    fracImageOfSliceChart_ne_zero Q hinj (fun h => hxj0 j (by rw [hxe j, show fb j = 0 from congrArg Subtype.val h, zero_div]))
  set ebF : Fin Q.sliceChart.r → Q.ExtendedFractionField := fun j => fracImageOfSliceChart Q ⟨fb j, hfbR j⟩ / fracImageOfSliceChart Q ⟨gb j, hgbR j⟩ with hebFdef
  have hebF : ∀ j, Q.IsSliceFractionImage (fb j / gb j) (ebF j) := fun j =>
    ⟨⟨fb j, hfbR j⟩, ⟨gb j, hgbR j⟩, hgb0 j, rfl, (mul_div_cancel₀ _ (hTg0 j)).symm⟩
  have hebF0 : ∀ j, ebF j ≠ 0 := fun j => div_ne_zero (hTf0 j) (hTg0 j)
  set xt : Fin Q.sliceChart.r → Q.ExtendedFractionField := fun j => ebF j * algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (1 + s j) with hxtdef
  have hxt : ∀ j, Q.IsFractionImage (truncatedFlow P.normalizedDerivation P.sliceElement N (xf j) / truncatedFlow P.normalizedDerivation P.sliceElement N (xg j)) (xt j) := fun j => himg j (ebF j) (hebF j)

  have hmon : ∀ i, ∏ j, ebF j ^ Q.sliceChart.monomialExponent i j = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.sliceBoundaryInCompletion i) ^ Q.sliceChart.chartRootOrder := by
    intro i
    have h1 : Q.IsSliceFractionImage (∏ j, Q.sliceChart.x j ^ Q.sliceChart.monomialExponent i j) (∏ j, ebF j ^ Q.sliceChart.monomialExponent i j) :=
      isSliceFractionImage_prod Q _ _ _ fun j _ => isSliceFractionImage_zpow Q (by rw [hxe j]; exact hebF j) (hxj0 j) (hebF0 j) _
    have h2 : Q.IsSliceFractionImage (((Q.sliceChart.monomialParam i : Q.sliceChart.R) : Q.sliceAmbient) ^ Q.sliceChart.chartRootOrder) (fracImageOfSliceChart Q (Q.sliceChart.monomialParam i) ^ Q.sliceChart.chartRootOrder) :=
      isSliceFractionImage_pow Q (isSliceFractionImage_fracImageOfSliceChart Q _) _
    rw [hRat.2.1.2.2.1 i] at h2
    exact isSliceFractionImage_unique Q hinj h1 h2

  set M := N + 1 - Finset.univ.sup C with hMdef
  have hM1 : 1 ≤ M := by omega
  let xv : Fin Q.sliceChart.r → Option (ChartVars Q.sliceChart) := fun j => some (.inl j)
  have hPPe : Q.boundaryProduct = ∏ j, (X (xv j) : SliceCompletionWithVariable Q.sliceChart) := Finset.prod_congr rfl fun j _ => sliceBoundaryInCompletion_eq_X Q hcmpH hincl j
  have hJmax : Ideal.span {Q.boundaryProduct} ^ M ≤ IsLocalRing.maximalIdeal (SliceCompletionWithVariable Q.sliceChart) := by
    rw [hPPe]; exact span_prod_X_pow_le_maximalIdeal xv hr hM1
  have hsJ : ∀ j, s j ∈ Ideal.span {Q.boundaryProduct} ^ M := fun j =>
    Ideal.pow_le_pow_right (show M ≤ N + 1 - C j by have := hCj j; have := Finset.le_sup (f := C) (Finset.mem_univ j); omega) (hs j)
  have hY : ∀ i, IsOneAddMem (Ideal.span {Q.boundaryProduct} ^ M) (∏ j, algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (1 + s j) ^ Q.sliceChart.monomialExponent i j) :=
    fun i => isOneAddMem_prod _ _ fun j _ => isOneAddMem_zpow hJmax ⟨s j, hsJ j, rfl⟩ _
  choose σ hσJ hσe using hY
  have hmp : 0 < Q.sliceChart.chartRootOrder := hRat.2.1.2.1
  haveI : CharZero Q.sliceChart.κ := charZero_coefficientField
  have hroot : ∀ i, ∃ t ∈ Ideal.span {Q.boundaryProduct} ^ M, (1 + t) ^ Q.sliceChart.chartRootOrder = 1 + σ i := by
    intro i
    rw [hPPe] at hσJ ⊢
    exact exists_pow_eq_one_add_of_mem_span_prod xv hr hmp hM1 (hσJ i)
  choose t htJ hte using hroot
  refine ⟨xt, fun i => algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.sliceBoundaryInCompletion i * (1 + t i)), hxt, fun i => ⟨?_, t i, htJ i, rfl⟩⟩
  calc algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.sliceBoundaryInCompletion i * (1 + t i)) ^ Q.sliceChart.chartRootOrder
      = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.sliceBoundaryInCompletion i) ^ Q.sliceChart.chartRootOrder * algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField ((1 + t i) ^ Q.sliceChart.chartRootOrder) := by
        rw [map_mul, mul_pow, map_pow]
    _ = (∏ j, ebF j ^ Q.sliceChart.monomialExponent i j) * ∏ j, algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (1 + s j) ^ Q.sliceChart.monomialExponent i j := by
        rw [hte, hmon, ← hσe]
    _ = ∏ j, xt j ^ Q.sliceChart.monomialExponent i j := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ => (mul_zpow _ _ _).symm

end

end Foliation.AllRanks.Local.Slicing
