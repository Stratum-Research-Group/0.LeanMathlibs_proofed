import Desingularization.SemistableReduction.SeriesFamilies.CubeRestrictionDefs
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.CubeLiftDefs
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

def _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeStableIdealsPullback : Prop := ∀ (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ),
  _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N →
  (∀ J, A.IsStable J → B.IsStable (pullAlong i A.space J)) ∧
  (∀ J, Desingularization.LogRegularModels.IsCoherentIdeal A.space J → Desingularization.LogRegularModels.IsCosupportedIn A.space J A.F.π → Desingularization.LogRegularModels.IsCoherentIdeal B.space (pullAlong i A.space J) ∧ Desingularization.LogRegularModels.IsCosupportedIn B.space (pullAlong i A.space J) B.F.π) ∧
  (∀ a, B.IsStable (principalIdeal (v a)) ∧ ∀ R' ∈ B.space, v a ∈ Desingularization.LogRegularModels.monomials B.F.π R')

def _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeRestrictionOfPoints : Prop := ∀ (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ),
  _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N →
  ∀ u ∈ B.F.tube B.space, ∃ w ∈ A.F.tube A.space, IsRestriction i u w ∧ B.idealNorm B.F.π u = A.idealNorm A.F.π w ∧
    (∀ J, Desingularization.LogRegularModels.IsCoherentIdeal A.space J → B.idealNorm (pullAlong i A.space J) u = A.idealNorm J w) ∧
    ∀ s, A.F.IsAdmissibleIdeal A.space s → ∀ y y', IsCenterOnNormalizedBlowup A.F s w y → IsCenterOnNormalizedBlowup B.F (pullAlong i A.space s) u y' → Desingularization.LogRegularModels.Dominates y' (y.map i)

def _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeGaussExtension : Prop := ∀ (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ),
  _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N →
  ∀ w ∈ A.F.tube A.space, ∀ r : ι → ℝ, (∀ a, A.idealNorm A.F.π w ^ N a ≤ r a ∧ r a ≤ 1) →
    ∃ u ∈ B.F.tube B.space, IsRestriction i u w ∧ ∀ a, u.v (v a) = r a

def _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubePreimageInvariantOpen : Prop := ∀ (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ),
  _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N →
  ∀ s V, A.F.IsAdmissibleIdeal A.space s → Desingularization.LogRegularModels.IsOpenSubspace V (Desingularization.LogRegularModels.normalizedBlowup A.space s) → A.F.G.IsCoveredByInvariantCharts V → ∀ J', B.F.IsAdmissibleIdeal B.space J' →
    let V' := {z ∈ Desingularization.LogRegularModels.normalizedBlowup B.space (mulIdeal (pullAlong i A.space s) J') | ∃ y ∈ V, Desingularization.LogRegularModels.Dominates z (y.map i)};
    Desingularization.LogRegularModels.IsOpenSubspace V' (Desingularization.LogRegularModels.normalizedBlowup B.space (mulIdeal (pullAlong i A.space s) J')) ∧ B.F.G.IsCoveredByInvariantCharts V'

def _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeGoodnessPullback : Prop := ∀ (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ),
  _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N → ∀ s, A.F.IsAdmissibleIdeal A.space s → ∀ u ∈ B.F.tube B.space, ∀ w, IsRestriction i u w → IsLogRegularAtCenterOnBlowup A.F s w →
  IsLogRegularAtCenterOnBlowup B.F (pullAlong i A.space s) u

def _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeHasseNormsBallSupremaEq : Prop := ∀ (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ),
  _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N → ∀ s, A.F.IsAdmissibleIdeal A.space s → ∀ u ∈ B.F.tube B.space, ∀ w, IsRestriction i u w → IsLogRegularAtCenterOnBlowup A.F s w →
  ∀ J, A.F.IsAdmissibleIdeal A.space J →
    (∀ n, maxDerivNorm B.F (pullAlong i A.space s) (pullAlong i A.space J) n u = maxDerivNorm A.F s J n w) ∧
    ∀ r, 0 ≤ r → r ≤ 1 → ballSup B.F (pullAlong i A.space s) (pullAlong i A.space J) r u = ballSup A.F s J r w

end Desingularization.SemistableReduction.BallFamilies
