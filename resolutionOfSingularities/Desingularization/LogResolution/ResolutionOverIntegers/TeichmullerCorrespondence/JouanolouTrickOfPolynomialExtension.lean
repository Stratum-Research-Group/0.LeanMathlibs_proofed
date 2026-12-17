import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.JouanolouTrickOfAffineTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.GradingOfPurelyTranscendental
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.AffineTorsorChartSpec
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.AffineTorsorPullbackSnc
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

theorem jouanolouTrickNoetherian_of_affineTorsorPullbackSnc (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] (hB : ChartAxioms Λ) (hGr : GradingProperties Λ) (hV : VarietyProperties Λ)
    (hI : IdealSheafProperties Λ) (hS : AffineTorsorPullbackSnc Λ) : JouanolouTrickNoetherian Λ :=
  jouanolouTrickNoetherian_of_affineTorsorProperties Λ hB hGr hV hI (gradingExtendsToPurelyTranscendental Λ) (affineTorsorCoordsAlgebraicIndependent Λ) (affineTorsorChartSpecEqPreimage_of_varietyProperties Λ hB hV) (affineTorsorIsAffine_of_varietyProperties Λ hB hV)
    (affineTorsorSurjective_of_chartAxioms Λ hB) hS

theorem jouanolouTrickNoetherian_of_sncPrincipalOfPolynomialExtension (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] (hB : ChartAxioms Λ) (hGr : GradingProperties Λ) (hV : VarietyProperties Λ)
    (hI : IdealSheafProperties Λ) (hSncPrincipalOfPolyExt : SncPrincipalOfPolynomialExtension Λ) : JouanolouTrickNoetherian Λ :=
  jouanolouTrickNoetherian_of_affineTorsorPullbackSnc Λ hB hGr hV hI (affineTorsorPullbackSnc_of_sncPrincipalOfPolynomialExtension Λ hB hV hSncPrincipalOfPolyExt)

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
