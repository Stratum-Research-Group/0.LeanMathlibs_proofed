import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryChartPresentations
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IntLocalizationAtPrime.LocalizationInstances
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IntegersLocalizedAtPrime.IntegersLocalizedAtPrime
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MatchedSncLogCoordinates
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PrimeResidueFieldRegularity.PrimeResidueFieldRegularity
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PrimeResidueFieldRegularity.UniquePrimeOver
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncCorrespondenceFromLiftingStep
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncCorrespondenceAtPrime
section
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IntLocalizationAtPrime.untiltLiftingStep [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (WittVector p O)] [Algebra (ULift.{u} (ZMod p)) O] :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart V (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (ULift.{u} (ZMod p)) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tilt_snc_data_of_untilt_jacobian_chart_of_prime_residue_field V _ _ (Ideal.span {(p : ℤ)}).primeCompl (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IntLocalizationAtPrime.isLocalization p _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IntegersLocalizedAtPrime.liftedZMod_nat_surjective p)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PrimeResidueFieldRegularity.unique_prime_over V _ _ (Ideal.span {(p : ℤ)}).primeCompl (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IntLocalizationAtPrime.isLocalization p _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IntegersLocalizedAtPrime.liftedZMod_nat_surjective p))

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.sncCorrespondence_intLocalizationAtPrime [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (WittVector p O)] [Algebra (ULift.{u} (ZMod p)) O] :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltUntiltSncChartGivenEvalSeminorm V (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (ULift.{u} (ZMod p)) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.sncCorrespondence_intLocalizationAtPrime_of_untiltLiftingStep V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IntLocalizationAtPrime.untiltLiftingStep V)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.logCoordinatesOfMonomialGenerator_intLocalizationAtPrime [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (WittVector p O)] [Algebra (ULift.{u} (ZMod p)) O] :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsMatchedSncLogCoordinatesGivenEvalSeminorm V (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (ULift.{u} (ZMod p)) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.logCoordinatesOfMonomialGenerator_intLocalizationAtPrime_of_untiltLiftingStep V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IntLocalizationAtPrime.untiltLiftingStep V)

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncCorrespondenceAtPrime
