import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.LogRegularGaussCenters
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
def SncWhereRadiusIsUnitPreserved : Prop :=
  (∀ (A : LocalizedFrame k) (I I' : IdealSheaf k A.K) (F' : TorusVarietyWithBoundary k A.K A.j) (c' : PresentationChain F' F'.X) (pp : BoundaryIdealPrincipal F'), A.IsStable I →
    BallAppending.IsLocalization A.F F' A.c c' I' → BirationalSubalgebras.LiesOver (normalizedBlowup A.space I') (normalizedBlowup A.space I) →
    (∀ R' ∈ normalizedBlowup A.space I', ∀ R ∈ normalizedBlowup A.space I, Dominates R' R → IsLogRegular A.boundaryIdeal R → IsSimpleNormalCrossingsAt A.boundaryIdeal R') → IsSncWhereRadiusIsUnit (withFrame A F' c' pp)) ∧
  ∀ (A : LocalizedFrame k) (F' : TorusVarietyWithBoundary k A.K A.j) (c' : PresentationChain F' F'.X) (pp : BoundaryIdealPrincipal F'), IsSncWhereRadiusIsUnit A →
    BallAppending.IsLocalization A.F F' A.c c' unitIdeal → IsSncWhereRadiusIsUnit (withFrame A F' c' pp)
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
