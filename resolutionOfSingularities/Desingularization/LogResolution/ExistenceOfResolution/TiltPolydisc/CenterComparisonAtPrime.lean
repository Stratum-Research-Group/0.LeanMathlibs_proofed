import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IntLocalizationAtPrime.LocalizationInstances
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IntegersLocalizedAtPrime.IntegersLocalizedAtPrime
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PrincipalBoundaryCenterCondition
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterComparisonAtPrime
section
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.centerLeIffTiltCenterLe_intLocalizationAtPrime [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (WittVector p O)] [Algebra (ULift.{u} (ZMod p)) O] (hF1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod V) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterLeIffTiltCenterLeOfPrincipalBoundary V (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (ULift.{u} (ZMod p)) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IntegersLocalizedAtPrime.boundary_tubes_chart_of_dvr V _ _ (Ideal.span {(p : ℤ)}).primeCompl (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IntLocalizationAtPrime.isLocalization p _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IntegersLocalizedAtPrime.liftedZMod_nat_surjective p) hF1

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterComparisonAtPrime
