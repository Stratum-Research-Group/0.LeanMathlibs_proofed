import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.FunctionFieldModelProperties
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable (k : Type u) [Field k]

def ExistsTwoBlowupsRegularSnc [Desingularization.LogResolution.FFiniteCharPos k] : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (F : TorusVarietyWithBoundary k K 0), CubeVariables.ResolutionPredicates.BoundaryIdealPrincipal F →
  CubeVariables.ResolutionPredicates.ExtendsModelFromRegion F (trivialChain F) → ∃ (I m : IdealSheaf k K), IsCoherentIdeal F.X I ∧ IsCoherentIdeal (normalizedBlowup F.X I) m ∧ IsNormalSeparatedVariety (normalizedBlowup F.X I) ∧
    IsNormalSeparatedVariety (normalizedBlowup (normalizedBlowup F.X I) m) ∧
    (∀ R ∈ F.X, (1 : K) ∈ F.π R → (1 : K) ∈ I R) ∧
    (∀ R ∈ normalizedBlowup F.X I, (1 : K) ∈ pullback F.X F.π R → (1 : K) ∈ m R) ∧
    (∀ R ∈ normalizedBlowup (normalizedBlowup F.X I) m, IsRegularLocalRing R) ∧
    ∀ R ∈ normalizedBlowup (normalizedBlowup F.X I) m, IsSimpleNormalCrossingsAt (pullback F.X F.π) R
end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
