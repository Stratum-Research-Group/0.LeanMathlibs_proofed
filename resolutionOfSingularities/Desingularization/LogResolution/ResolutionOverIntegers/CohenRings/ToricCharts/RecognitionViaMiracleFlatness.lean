import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.FlatnessOfRelativelyPerfect
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.LocalizationFlatOverToricPolynomial
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.RecognitionOfFlatLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.FlatOfFormallySmooth
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace FlatnessOfRelativelyPerfect
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.FlatRelativelyPerfectRecognition

variable {p : ℕ} [Fact p.Prime]

theorem existsAwayFlatOfRelativelyPerfect : ExistsAwayFlatOfRelativelyPerfect.{u} p :=
  existsAwayFlatOfRelativelyPerfect_of_flatOfFormallySmooth (p := p) Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.flatOfFormallySmoothNoetherian.{0, u}

theorem recognitionLemma_of_miracleFlatness (hM : MiracleFlatness.{0, u}) (hF : FlatOfFlatOverBaseAndClosedFiber.{0, 0, u}) :
    RecognitionLemma.{u} p :=
  FrobeniusTwist.recognitionLemma_of_localizationFlatOverToricPolynomial (AugmentationIdealFlatness.localizationFlatOverToricPolynomial hM hF) (existsAwayFlatOfRelativelyPerfect (p := p))

end FlatnessOfRelativelyPerfect
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
