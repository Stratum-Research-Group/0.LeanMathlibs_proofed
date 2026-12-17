import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeFamily
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

def CubePullbackStable : Prop := ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ),
  IsCube A B i v N →
  (∀ J, A.IsStable J → B.IsStable (pullbackIdeal i A.space J)) ∧
  (∀ J, IsCoherentIdeal A.space J → IsCosupportedIn A.space J A.F.π → IsCoherentIdeal B.space (pullbackIdeal i A.space J) ∧ IsCosupportedIn B.space (pullbackIdeal i A.space J) B.F.π) ∧
  (∀ a, B.IsStable (principalIdeal (v a)) ∧ ∀ R' ∈ B.space, v a ∈ monomials B.F.π R')

def CubePointRestriction : Prop := ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ),
  IsCube A B i v N →
  ∀ u ∈ B.F.tube B.space, ∃ w ∈ A.F.tube A.space, IsRestriction i u w ∧ B.idealNorm B.F.π u = A.idealNorm A.F.π w ∧
    (∀ J, IsCoherentIdeal A.space J → B.idealNorm (pullbackIdeal i A.space J) u = A.idealNorm J w) ∧
    ∀ s, A.F.IsAdmissibleIdeal A.space s → ∀ y y', IsCenterOnBlowup A.F s w y → IsCenterOnBlowup B.F (pullbackIdeal i A.space s) u y' → Dominates y' (y.map i)

def CubeGaussExtensionExists : Prop := ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ),
  IsCube A B i v N →
  ∀ w ∈ A.F.tube A.space, ∀ r : ι → ℝ, (∀ a, A.idealNorm A.F.π w ^ N a ≤ r a ∧ r a ≤ 1) →
    ∃ u ∈ B.F.tube B.space, IsRestriction i u w ∧ ∀ a, u.v (v a) = r a

def CubePreimageOpenInvariant : Prop := ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ),
  IsCube A B i v N →
  ∀ s V, A.F.IsAdmissibleIdeal A.space s → IsOpenIn V (normalizedBlowup A.space s) → A.F.G.IsCoveredByGradedCharts V → ∀ J', B.F.IsAdmissibleIdeal B.space J' →
    let V' := {z ∈ normalizedBlowup B.space (mulIdeal (pullbackIdeal i A.space s) J') | ∃ y ∈ V, Dominates z (y.map i)};
    IsOpenIn V' (normalizedBlowup B.space (mulIdeal (pullbackIdeal i A.space s) J')) ∧ B.F.G.IsCoveredByGradedCharts V'

def CubeTubeGoodOfGood : Prop := ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ),
  IsCube A B i v N → ∀ s, A.F.IsAdmissibleIdeal A.space s → ∀ u ∈ B.F.tube B.space, ∀ w, IsRestriction i u w → IsLogRegularAtCenter A.F s w →
  IsLogRegularAtCenter B.F (pullbackIdeal i A.space s) u

def CubeHasseNormBallSupEq : Prop := ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ),
  IsCube A B i v N → ∀ s, A.F.IsAdmissibleIdeal A.space s → ∀ u ∈ B.F.tube B.space, ∀ w, IsRestriction i u w → IsLogRegularAtCenter A.F s w →
  ∀ J, A.F.IsAdmissibleIdeal A.space J →
    (∀ n, maxDerivNorm B.F (pullbackIdeal i A.space s) (pullbackIdeal i A.space J) n u = maxDerivNorm A.F s J n w) ∧
    ∀ r, 0 ≤ r → r ≤ 1 → ballSup B.F (pullbackIdeal i A.space s) (pullbackIdeal i A.space J) r u = ballSup A.F s J r w

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
