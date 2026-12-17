import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPullbackSurjectivity.ClosedPointsOfUntiltPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.StrictChartsAndLocalizedDomains
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.RingNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.NormalizedBlowupsAndChartPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPullbackSurjectivity.ChartPointLifts
open AlgebraicGeometry CategoryTheory NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPullbackSurjectivity.exists_chart_point_lift (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp) (hF1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp) {V : Scheme.{u}} (χ' χ'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p)
    (Φ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p χ'.C χ''.C) (φq' : (χ'.S ⧸ Ideal.span {χ'.C.equation p}) →+* (χ''.S ⧸ Ideal.span {χ''.C.equation p}))
    (hq : φq'.comp (Ideal.Quotient.mk _) = (Ideal.Quotient.mk _).comp Φ'.Φ)
    (hc : χ''.c ≫ 𝟙 V = Spec.map (CommRingCat.ofHom φq') ≫ χ'.c)
    (j : χ'.S →+* WittVector p O) (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ' j) (w'' : χ''.Domain)
    (hw : (Spec.map (CommRingCat.ofHom φq')).base w'' =
      (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ' j))).base (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPullbackSurjectivity.closedPoint Vp _ hj.2)) :
    ∃ j'' : χ''.S →+* WittVector p O, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ'' j'' ∧
      Ideal.span {j'' (χ''.C.equation p)} = Ideal.span {j (χ'.C.equation p)} ∧
      ∀ s, j'' (Φ'.Φ s) - j s ∈ Ideal.span {j (χ'.C.equation p)} := by
  have hC := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp
  have hξ := hj.2
  have het : Etale (Spec.map (CommRingCat.ofHom φq')) := by
    have h1 : Etale (Spec.map (CommRingCat.ofHom φq') ≫ χ'.c) := by
      rw [← hc, Category.comp_id]; exact χ''.et
    exact MorphismProperty.of_postcomp (W := @Etale) (W' := @Etale) _ χ'.c χ'.et h1
  obtain ⟨η, hη⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.exists_lift_to_etale_chart_of_closed_point p O Vp hAC hF1 (j (χ'.C.equation p)) hξ χ'.Domain _ _ het
    (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ' j))) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPullbackSurjectivity.closedPoint Vp _ hξ) (fun x => Iff.rfl) ⟨w'', hw⟩
  have hh : CommRingCat.ofHom φq' ≫ CommRingCat.ofHom η = CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ' j) :=
    Spec.map_injective (by rw [Spec.map_comp]; exact hη)
  have key : ∀ y, η (φq' y) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ' j y := fun y => by
    have := congrArg (fun g => (CommRingCat.Hom.hom g) y) hh
    simpa using this
  have hqs : ∀ s, φq' (Ideal.Quotient.mk _ s) = Ideal.Quotient.mk _ (Φ'.Φ s) := fun s => RingHom.congr_fun hq s
  set g'' : χ''.S ⧸ Ideal.span {χ''.C.equation p} := Ideal.Quotient.mk _ (∏ l, χ''.C.coord l ^ χ''.C.α l) with hg''
  have e1 : η g'' * η (Ideal.Quotient.mk _ Φ'.wπ) =
      Ideal.Quotient.mk (Ideal.span {j (χ'.C.equation p)}) (j (∏ i, χ'.C.coord i ^ χ'.C.α i)) := by
    rw [← map_mul, hg'', ← map_mul, ← Φ'.hπ, ← hqs, key]; rfl
  have hu : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp (j (χ'.C.equation p)) (η (Ideal.Quotient.mk _ Φ'.wπ)) = 1 :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPullbackSurjectivity.untiltRingNorm_eq_one_of_isUnit Vp hξ _ ((Φ'.wπ_unit.map (Ideal.Quotient.mk _)).map η)
  have e2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp (j (χ'.C.equation p)) (η g'') = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ'.C.equation p)) (j (∏ i, χ'.C.coord i ^ χ'.C.α i)) := by
    have := congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp (j (χ'.C.equation p))) e1
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.untiltRingNorm_mul Vp _ hC hξ, hu, mul_one, (hC _ hξ).1] at this
    exact this
  obtain ⟨τ₀, hτ, hne, hlt⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltNorm_monomial Vp χ' j hj
  obtain ⟨j'', hj'', hsp, hmk⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPointHasChartLift p V χ'' O Vp hAC hF1 (j (χ'.C.equation p)) hξ η
    ⟨Function.surjInv Ideal.Quotient.mk_surjective (η g''), Function.surjInv_eq _ _,
      by show 0 < _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp _ (η g''); rw [e2, hτ]; exact pos_iff_ne_zero.2 fun h0 => hne (Vp.eq_zero _ h0),
      by show _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp _ (η g'') < 1; rw [e2, hτ]; exact hlt⟩
  refine ⟨j'', hj'', hsp, fun s => ?_⟩
  rw [← Ideal.Quotient.eq, hmk, ← hqs, key]; rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BallPullbackSurjectivity.ChartPointLifts
