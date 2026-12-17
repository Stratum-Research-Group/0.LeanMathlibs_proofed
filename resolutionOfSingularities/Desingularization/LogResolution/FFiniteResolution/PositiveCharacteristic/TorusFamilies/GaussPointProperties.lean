import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.GaussPointUniqueness
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.GaussPointCenters
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras

universe u

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem gaussPointProperties (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hA : PowerSeriesMapProperties k) (hG : GaussNormProperties k) (hC : ChainProperties k) (hP : ValuativePointProperties k)
    (hM : ModelProperties k) (hN : NormalizedBlowupProperties k) (hId : IdealSheafProperties k) (hIc : IntegralClosureProperties k) (hKp : PreservationProperties k) (hKr : KrullProperty k) (hS : StabilityProperties k)
    (hGD : GoodnessDescendsFromGenericTranslate k) (hT : TorusPresentationProperties k) : GaussPointProperties k := by
  have hGaussPointExistsUnique := gaussPointExistsUnique_of_stabilityProperties k hA hC hG hB hV hP hM hId hIc hS
  exact
    { gen := GaussPointCenters.gaussNorm_eq_and_isGenericTranslate_of_mem_normalizedBlowup k hB hV hA hG hC hP hM hN
      gen0 := GaussPoints.gaussNorm_eq_and_isGenericTranslate k hA hC hG hB hV hP hM
      inv := GaussPoints.isInvariantPoint_and_isGaussPoint_self k hA hC hG hB hV hP hM
      gaussPointOfNormalizedBlowup := GaussPointCenters.mem_spec_and_ascends_of_isGaussPoint k hB hV hA hG hC hP hM hId hIc hKp hKr hS hGD
      same := GaussPointCenters.isGaussPoint_iff_of_sameFamiliesAt k hB hV hA hG hC hP hM hId hT hGaussPointExistsUnique }

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
