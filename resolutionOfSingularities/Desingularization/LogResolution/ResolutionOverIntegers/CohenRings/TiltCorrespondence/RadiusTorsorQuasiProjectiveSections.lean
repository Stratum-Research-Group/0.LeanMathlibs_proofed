import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuasiProjectiveRadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.RadiusTorsorSections
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.RadiusTorsorSpec
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.QuasiProjectiveSectionsDefs
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

theorem radiusTorsorHasQuasiProjectiveSections_of_openModel (k : Type u) [CommRing k] (hb : ChartAxioms k) (hv : VarietyProperties k) (hg : GradingProperties k) (hi : IdealSheafProperties k) (hm : ModelProperties k)
    (hk : KrullDomainProperty k) (hnf : NormalizationFinite k) (hni : NormalizationInvariant k) (hqo : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.OpenModelHasQuasiProjectiveSections k) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.RadiusTorsorHasQuasiProjectiveSections k :=
  Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.passesToRadiusTorsor_of_chartAxioms k hb hv hg hi hm hk hnf hni hqo

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
