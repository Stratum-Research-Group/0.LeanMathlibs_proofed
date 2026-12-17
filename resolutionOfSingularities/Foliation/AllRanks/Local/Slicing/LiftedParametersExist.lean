import Foliation.AllRanks.Local.Slicing.DegreeZeroCoordinates

set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxHeartbeats 3200000

universe u

namespace Foliation.AllRanks.Local.Slicing

section

open Statement.RationalCharts MvPowerSeries Slicing

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E} {P : SliceChoices D} (Q : SliceLiftChoices P)

theorem homogeneousCoordinate_image_eq {n ρ : ℕ} (hQ : Q.IsAdmissible n ρ) (p : Fin Q.sliceChart.c) (al' : Fin D.numBoundary → ℤ) (yf yg : E)
    (hY : Q.IsHomogeneousCoordinateLift p al' yf yg) :
    ∃ (bL : Fin Q.sliceChart.r → ℤ) (DY : ℕ), ∀ N, DY ≤ N → ∃ (yt : Q.ExtendedFractionField) (w s : SliceCompletionWithVariable Q.sliceChart), IsUnit w ∧ Q.IsBoundarySmall (N + 1 - DY) s ∧
      Q.IsFractionImage (truncatedFlow P.normalizedDerivation P.sliceElement N yf / laurentMonomial (scaledBoundary P.chart P.boundaryScale) (Sum.elim 0 al') / truncatedFlow P.normalizedDerivation P.sliceElement N yg * laurentMonomial D.n al') yt ∧
      yt = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField w * Q.completionLaurentMonomial bL *
        algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.completionInclusion (Q.sliceCompletionMap (Q.sliceChart.u p)) + s) := by
  obtain ⟨hap, -, fb, gb, hfbO, ⟨k₀, hk₀, hfbk⟩, hgbA, hgb0, hgbU, hfg, hfO, hfH, hjf, hg, hjg⟩ := hY
  obtain ⟨bL, D9, h9⟩ := exists_nonzeroDegree_lift_imgF Q hQ p al' hap fb gb k₀ hk₀ hfbk hgbA hgb0 hgbU hfg yf yg hfO hfH hjf hg hjg
  refine ⟨bL, D9, fun N hN => ?_⟩
  obtain ⟨k₂, -, hk₂e, -, w, s, hw, hs, himg⟩ := h9 N hN
  refine ⟨_, w, s, hw, hs, ?_, rfl⟩
  have hz : laurentMonomial (scaledBoundary P.chart P.boundaryScale) (Sum.elim 0 al') ≠ 0 := laurentMonomial_ne_zero (zs_ne_zero' P hQ.1) _
  rw [hk₂e, mul_div_cancel_right₀ _ hz]
  exact himg

end

variable (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem existsLiftedParameters : ExistsLiftedParameters k Ω := by
  classical
  intro n ρ E _ _ D P Q hQ xf xg tf tg al' yf yg fl gl hL
  obtain ⟨hLx, hLt, hLy, hLY⟩ := hL
  obtain ⟨Dx, hDx⟩ := exists_isLiftedBoundaryParams Q hQ xf xg hLx
  have hA : ∀ p, ∃ Da : ℕ, Q.sliceChart.center p ≠ 0 → ∀ N, Da ≤ N → ∃ yt atF : Q.ExtendedFractionField,
      Q.IsFractionImage (truncatedFlow P.normalizedDerivation P.sliceElement N (yf p) / truncatedFlow P.normalizedDerivation P.sliceElement N (yg p)) yt ∧
      (∃ aF, Q.IsSliceFractionImage (Q.sliceChart.center p) aF ∧ ∃ s, Q.IsBoundarySmall (N + 1 - Da) s ∧ atF - aF = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField s) ∧
      (∃ φ : Algebra.adjoin k (Set.range (Q.sliceChart.centerParam p)) →ₐ[k] E,
        (∀ l, φ ⟨Q.sliceChart.centerParam p l, Algebra.subset_adjoin (Set.mem_range_self l)⟩ =
          truncatedFlow P.normalizedDerivation P.sliceElement N (fl p l) / truncatedFlow P.normalizedDerivation P.sliceElement N (gl p l)) ∧
        ∃ cF : ℕ → Q.ExtendedFractionField, (∀ i, Q.IsFractionImage (((Q.sliceChart.centerPoly p).map φ.toRingHom).coeff i) (cF i)) ∧
          ∑ i ∈ Finset.range (((Q.sliceChart.centerPoly p).map φ.toRingHom).natDegree + 1), cF i * atF ^ i = 0) := by
    intro p
    by_cases hap : Q.sliceChart.center p = 0
    · exact ⟨0, fun h => absurd hap h⟩
    · obtain ⟨Da, h⟩ := degreeZeroCoordinate_lift_and_root Q hQ p hap (yf p) (yg p) (hLy p hap).1 (fl p) (gl p) (hLy p hap).2 xf xg hLx
      exact ⟨Da, fun _ => h⟩
  choose Da hDa using hA
  have hB : ∀ p, ∃ (bL : Fin Q.sliceChart.r → ℤ) (DY : ℕ), Q.sliceChart.center p = 0 → ∀ N, DY ≤ N →
      ∃ (yt : Q.ExtendedFractionField) (w s : SliceCompletionWithVariable Q.sliceChart), IsUnit w ∧ Q.IsBoundarySmall (N + 1 - DY) s ∧
        Q.IsFractionImage (truncatedFlow P.normalizedDerivation P.sliceElement N (yf p) / laurentMonomial (scaledBoundary P.chart P.boundaryScale) (Sum.elim 0 (al' p)) / truncatedFlow P.normalizedDerivation P.sliceElement N (yg p) *
          laurentMonomial D.n (al' p)) yt ∧
        yt = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField w * Q.completionLaurentMonomial bL *
          algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.completionInclusion (Q.sliceCompletionMap (Q.sliceChart.u p)) + s) := by
    intro p
    by_cases hap : Q.sliceChart.center p = 0
    · obtain ⟨bL, DY, h⟩ := homogeneousCoordinate_image_eq Q hQ p (al' p) (yf p) (yg p) (hLY p hap)
      exact ⟨bL, DY, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h hap⟩
  choose bL DY hDY using hB
  choose bσ wσ hwσ xσ hxσI hxσe using fun i => exists_isFractionImage_boundaryRoot Q hQ i
  obtain ⟨b1, w1, hw1, x1, hx1I, hx1e⟩ := exists_isFractionImage_liftedSliceVariable Q hQ
  refine ⟨max Dx (max (Finset.univ.sup Da) (Finset.univ.sup DY)), fun D0 N hD0 hN => ?_⟩
  have hDxD0 : Dx ≤ D0 := le_trans (le_max_left _ _) hD0
  have hDaD0 : ∀ p, Da p ≤ D0 := fun p =>
    le_trans (Finset.le_sup (f := Da) (Finset.mem_univ p)) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hD0))
  have hDYD0 : ∀ p, DY p ≤ D0 := fun p =>
    le_trans (Finset.le_sup (f := DY) (Finset.mem_univ p)) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hD0))
  obtain ⟨xt, xtt, hxt, hxtt⟩ := hDx N (le_trans hDxD0 hN)
  have hxtt' : Q.IsLiftedBoundaryParams xt (N + 1 - D0) xtt := isLiftedBoundaryParams_mono Q hxtt (by omega)
  choose ttF httF using fun j => exists_isFractionImage_degreeZeroLift Q hQ (hLt j) N
  have hper : ∀ p, ∃ ytp atp : Q.ExtendedFractionField,
      (Q.sliceChart.center p ≠ 0 → Q.IsFractionImage (truncatedFlow P.normalizedDerivation P.sliceElement N (yf p) / truncatedFlow P.normalizedDerivation P.sliceElement N (yg p)) ytp ∧
        (∃ aF, Q.IsSliceFractionImage (Q.sliceChart.center p) aF ∧ ∃ s, Q.IsBoundarySmall (N + 1 - D0) s ∧ atp - aF = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField s) ∧
        (∃ φ : Algebra.adjoin k (Set.range (Q.sliceChart.centerParam p)) →ₐ[k] E,
          (∀ l, φ ⟨Q.sliceChart.centerParam p l, Algebra.subset_adjoin (Set.mem_range_self l)⟩ =
            truncatedFlow P.normalizedDerivation P.sliceElement N (fl p l) / truncatedFlow P.normalizedDerivation P.sliceElement N (gl p l)) ∧
          ∃ cF : ℕ → Q.ExtendedFractionField, (∀ i, Q.IsFractionImage (((Q.sliceChart.centerPoly p).map φ.toRingHom).coeff i) (cF i)) ∧
            ∑ i ∈ Finset.range (((Q.sliceChart.centerPoly p).map φ.toRingHom).natDegree + 1), cF i * atp ^ i = 0)) ∧
      (Q.sliceChart.center p = 0 → ∃ (w s : SliceCompletionWithVariable Q.sliceChart), IsUnit w ∧ Q.IsBoundarySmall (N + 1 - D0) s ∧
        Q.IsFractionImage (truncatedFlow P.normalizedDerivation P.sliceElement N (yf p) / laurentMonomial (scaledBoundary P.chart P.boundaryScale) (Sum.elim 0 (al' p)) / truncatedFlow P.normalizedDerivation P.sliceElement N (yg p) *
          laurentMonomial D.n (al' p)) ytp ∧
        ytp = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField w * Q.completionLaurentMonomial (bL p) *
          algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.completionInclusion (Q.sliceCompletionMap (Q.sliceChart.u p)) + s)) := by
    intro p
    by_cases hap : Q.sliceChart.center p = 0
    · obtain ⟨yt, w, s, hw, hs, hyI, hye⟩ := hDY p hap N (le_trans (hDYD0 p) hN)
      exact ⟨yt, 0, fun h => absurd hap h, fun _ =>
        ⟨w, s, hw, Ideal.pow_le_pow_right (by have := hDYD0 p; omega) hs, hyI, hye⟩⟩
    · obtain ⟨yt, atF, hyI, ⟨aF, haF, s, hs, hse⟩, hφ⟩ := hDa p hap N (le_trans (hDaD0 p) hN)
      exact ⟨yt, atF, fun _ => ⟨hyI, ⟨aF, haF, s, Ideal.pow_le_pow_right (by have := hDaD0 p; omega) hs, hse⟩, hφ⟩,
        fun h => absurd h hap⟩
  choose yt atF hytA hytB using hper
  let newF : Q.LiftedChartVars → Q.ExtendedFractionField := Sum.elim xtt (Sum.elim (fun i => xσ i / ∏ j, xtt j ^ bσ i j)
    (fun o => Option.elim o (x1 / ∏ j, xtt j ^ b1 j) (fun p => if Q.sliceChart.center p = 0 then yt p / ∏ j, xtt j ^ bL p j
      else (yt p - atF p) / ∏ i, xtt i ^ Q.sliceChart.radiusExponent p i)))
  refine ⟨xt, xtt, ttF, yt, atF, newF, fun j => ⟨hLx j, hxt j⟩, fun j => ⟨hLt j, httF j⟩, hxtt', fun i => rfl,
    fun i => ⟨bσ i, wσ i, hwσ i, xσ i, hxσI i, hxσe i, rfl⟩, ?_, ?_, ⟨b1, w1, hw1, x1, hx1I, hx1e, rfl⟩⟩
  · intro p hap
    obtain ⟨hyI, haF, hφ⟩ := hytA p hap
    refine ⟨(hLy p hap).1, hyI, haF, (hLy p hap).2, hφ, ?_⟩
    show (if Q.sliceChart.center p = 0 then _ else _) = _
    rw [if_neg hap]
  · intro p hap
    obtain ⟨w, s, hw, hs, hyI, hye⟩ := hytB p hap
    refine ⟨hLY p hap, hyI, bL p, w, s, hw, hs, hye, ?_⟩
    show (if Q.sliceChart.center p = 0 then _ else _) = _
    rw [if_pos hap]

theorem liftedChart_of_algebraicPowerSeriesIsHenselization (hN : CodimOne.ExternalFacts.AlgebraicPowerSeriesIsHenselization.{u}) : LiftedParametersExist k Ω :=
  liftedChart_of_existsSliceLifts_of_existsLiftedParameters k Ω hN (existsSliceLifts k Ω) (existsLiftedParameters k Ω)

end Foliation.AllRanks.Local.Slicing
