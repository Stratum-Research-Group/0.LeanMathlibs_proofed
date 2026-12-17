import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.MonomialFactorization
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.NormalizedBlowupMembership
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.RegularQuotientCondition
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.SaturatingUnits
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.TiltChartSurjection
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartAndSncConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartPresentationLocalizes.ChartDataAway
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.ChartOfLift
section
section
open IsLocalRing
universe u

section
variable {p : ℕ} [Fact p.Prime] {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb]
  [Algebra kb Kb] (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) {S'' : Type u} [CommRing S''] {C'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S''}
  (L0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C) C'')

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.chartOfLift : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S'' := { C'' with g := L0.wπ * L0.Φ D.C.g }

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.chartOfLift_coord (l : Fin D.n) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.chartOfLift D L0).coord l = C''.coord l := rfl

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.liftToChartOfLift : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p D.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.chartOfLift D L0) where
  Φ := L0.Φ
  a := L0.a
  a_zero := L0.a_zero
  u := L0.u
  u_unit := L0.u_unit
  hx := fun i hi => L0.hx i hi
  v := 1
  v_unit := isUnit_one
  map_relation := by
    have h : L0.Φ (∏ i, D.C.coord i ^ D.C.α i) = (∏ l, C''.coord l ^ C''.α l) * L0.wπ := L0.hπ
    show L0.Φ ((p : D.S) - (∏ i, D.C.coord i ^ D.C.α i) * D.C.g) =
      1 * ((p : S'') - (∏ l, C''.coord l ^ C''.α l) * (L0.wπ * L0.Φ D.C.g))
    rw [map_sub, map_mul, map_natCast, h]; ring
  wπ := L0.wπ
  wπ_unit := L0.wπ_unit
  hπ := L0.hπ

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.tiltLiftToChartOfLift : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.chartOfLift D L0)) where
  Φ := L0.Φ
  a := L0.a
  a_zero := L0.a_zero
  u := L0.u
  u_unit := L0.u_unit
  hx := fun i hi => L0.hx i hi
  v := 1
  v_unit := isUnit_one
  map_relation := by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.chartTilt_equation_eq_natCast, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.chartTilt_equation_eq_natCast, map_natCast, one_mul]
  wπ := L0.wπ
  wπ_unit := L0.wπ_unit
  hπ := L0.hπ

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.liftToChartOfLift_map : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.liftToChartOfLift D L0).Φ = L0.Φ := rfl
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.tiltLiftToChartOfLift_map : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.tiltLiftToChartOfLift D L0).Φ = L0.Φ := rfl

end
end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.ChartOfLift
