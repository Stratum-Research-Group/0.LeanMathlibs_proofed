import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.TorificMonoid
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
def GoodUnderToricMapOnWall : Prop := ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (N M : ℕ) (a b : IdealSheaf k A.K) (Ξ : IdealSheaf k B.K),
  IsCubeOneVariable A B i μ N → 0 < M → A.IsStable a → A.IsStable b → B.IsStable Ξ → ∀ R' ∈ wall A B i μ M a b Ξ, IsLogRegular B.boundaryIdeal R' →
  ∀ R'' ∈ normalizedBlowup {R'} (torificIdeal i μ M), IsLogRegular B.boundaryIdeal R'' ∧ IsLogRegular A.boundaryIdeal (R''.comap i)
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
