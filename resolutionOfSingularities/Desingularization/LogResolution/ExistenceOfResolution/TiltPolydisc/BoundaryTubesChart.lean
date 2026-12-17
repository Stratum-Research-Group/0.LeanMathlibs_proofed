import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.TiltReesPrimes
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PairChartOfBothDirections
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PrincipalBoundaryCenterCondition
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.ReesPrimesOverIntLocalization
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPairOfUntiltPair
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPointsOverBase
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TubesInCharts.PrincipalChartCenters
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltPairOfTiltPair
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ReesSpecialization
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryTubesChart
section
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundary_tubes_chart_of_axioms (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [CommRing kb]
    [Algebra Λ (WittVector p O)] [Algebra kb O] (M : Submonoid ℤ) [IsLocalization M Λ] [CharP kb p]
    (hkb : ∀ a : kb, ∃ n : ℕ, (n : kb) = a) (hF1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod V)
    (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms Λ) (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.GradingProperties Λ) (hV : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties Λ) (hNb : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties Λ) (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties Λ) (hRees : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesSpecializationCriterion Λ) (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IntegralClosureProperties Λ)
    (hVT : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativeCriterion Λ)
    (hB' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms kb) (hG' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.GradingProperties kb) (hV' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties kb) (hNb' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties kb) (hP' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties kb) (hRees' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesSpecializationCriterion kb) (hI' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IntegralClosureProperties kb)
    (hVT' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativeCriterion kb) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterLeIffTiltCenterLeOfPrincipalBoundary V Λ kb := by
  have hIf := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untilt_pair_of_tilt_pair_of_charts V Λ kb (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.reesPrimesConstantOnPolydisc_of_isLocalization_int V Λ kb M) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tilt_points_over_base_of_prime_field V Λ kb hkb hB' hI' hVT')
  have hOnlyIf := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tilt_pair_of_untilt_pair_of_base_charts V Λ kb M hB hI hVT (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltReesPrimesEqOfMaxNormConst_of_natCast_surjective V Λ kb hkb)
  have hPP := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.pair_chart_of_both_directions V Λ kb hF1 hIf hOnlyIf
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TubesInCharts.tubes_of_centersCompareOnPrincipalCharts V Λ kb (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation (V := V)) hB hG hV hNb hP hRees
    hB' hG' hV' hNb' hP' hRees' hPP

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryTubesChart
