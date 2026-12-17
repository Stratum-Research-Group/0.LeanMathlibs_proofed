import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.DominatedPointDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.RegularStalkImage
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.SchemeComparisonDefs
namespace Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.RegularStalkImageSupplement
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
section
universe u

section

section
variable {S : Scheme.{u}} [IsIntegral S]

end

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S]
  (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S k K)

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.stalk_isRegular_iff_image (k : Type u) [CommRing k] : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StalkRegularityIffImage k := by
  intro K _ _ S _ M x
  let e := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts.stalkEquivPoint M x
  refine ⟨⟨fun h => IsRegularLocalRing.of_ringEquiv e,
      fun h => IsRegularLocalRing.of_ringEquiv e.symm⟩,
    ⟨fun h => h.of_equiv e, fun h => h.of_equiv e.symm⟩⟩
end

end Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.RegularStalkImageSupplement
