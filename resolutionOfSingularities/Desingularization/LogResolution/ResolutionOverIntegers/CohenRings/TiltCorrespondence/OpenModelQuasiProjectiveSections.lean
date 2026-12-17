import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuasiProjectiveOpenModel
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuasiProjectiveOn
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.QuasiProjectiveSectionsDefs
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

theorem openModelHasQuasiProjectiveSections_of_chartAxioms (k : Type u) [CommRing k] (hB : ChartAxioms k) (hV : VarietyProperties k) (hId : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.OpenModelHasQuasiProjectiveSections k :=
  Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.passesToOpenModel_of_chartAxioms k hB hV hId hN

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
