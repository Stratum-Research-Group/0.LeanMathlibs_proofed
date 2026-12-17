import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryChartPresentations
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IntLocalizationAtPrime.LocalizationInstances
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IntegersLocalizedAtPrime.IntegersLocalizedAtPrime
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MatchedSncLogCoordinates
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PrimeResidueFieldCase.PrimeResidueFieldCase
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncCorrespondenceFromLiftingStep
section
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.sncCorrespondence_intLocalizationAtPrime_of_untiltLiftingStep [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (WittVector p O)] [Algebra (ULift.{u} (ZMod p)) O] (hU45 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart V (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (ULift.{u} (ZMod p))) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltUntiltSncChartGivenEvalSeminorm V (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (ULift.{u} (ZMod p)) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tilt_untilt_snc_chart_of_prime_residue_field V _ _ (Ideal.span {(p : ℤ)}).primeCompl (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IntLocalizationAtPrime.isLocalization p _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IntegersLocalizedAtPrime.liftedZMod_nat_surjective p) hU45

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.logCoordinatesOfMonomialGenerator_intLocalizationAtPrime_of_untiltLiftingStep [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (WittVector p O)] [Algebra (ULift.{u} (ZMod p)) O] (hU45 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart V (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (ULift.{u} (ZMod p))) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsMatchedSncLogCoordinatesGivenEvalSeminorm V (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (ULift.{u} (ZMod p)) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.matched_snc_log_coordinates_of_prime_residue_field V _ _ (Ideal.span {(p : ℤ)}).primeCompl (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IntLocalizationAtPrime.isLocalization p _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IntegersLocalizedAtPrime.liftedZMod_nat_surjective p) hU45

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncCorrespondenceFromLiftingStep
