import Desingularization.SemistableReduction.SncBlowups.CubeLocalUniformization
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.GaussExtensionRegularity
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
open Desingularization.Patching (Variable logRadiusBound)
universe u
section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
end
variable (k : Type u) [Field k]
def _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.TorusCarriedAndCubeTorusOfVariables : Prop := (∀ {K : Type u} [Field K] [Algebra k K] {j : ℕ} (G : Desingularization.LogRegularModels.TorusGrading k K j) (tor : LocalPresentation k K) (S R : Subalgebra k K),
    IsTorusPresentation G tor → G.IsInvariant S → S ≤ R → IsLocalSubalgebra R → InHenselization R S tor.τ) ∧
  ∀ (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ) (s : ℕ) (e : Fin s ≃ ι)
    (η' : B.Point) (C' : LogCoordinateSystem η'), _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v N → IsKeptByExtensionsAndVariableTori [A.c.tor] i (fun a => v (e a)) C' → C'.PreservesChart B.c.tor.τ
variable [Desingularization.PerfectBaseField k]
section
variable {k}
def _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.HasCubeModelSeeing (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (w : A.Point) (J : Desingularization.LogRegularModels.IdealSheaf k A.K) : Prop :=
  ∃ (s N : ℕ) (c : Fin s → ℝ), 0 < N ∧ (∀ a, Real.exp (-(N : ℝ)) < c a ∧ c a < 1) ∧
    ∀ (B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (e : Fin s ≃ ι), _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A B i v (fun _ => N) →
      ∃ W, B.IsStable W ∧ ∀ z ∈ B.F.link, ∀ w' ∈ A.levelSet w, IsRestriction i z w' → (∀ a, z.v (v (e a)) = c a) →
        B.ModelBoundsTaylorNorm W (pullAlong i A.space J) z
end
def _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.LocalPrincipalizationOrCube (n : ℕ) : Prop := ∀ A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k, A.effectiveDim ≤ n → ∀ w ∈ A.F.link, ∀ η, A.c.IsGaussPoint w η → η.R = ⊤ → ∀ J, A.IsStable J →
  (∃ I, A.IsStable I ∧ ∃ ξ ∈ Desingularization.LogRegularModels.normalizedBlowup A.space I, η.HasCenter ξ ∧ Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal ξ ∧ IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space J) ξ) ∨ _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.HasCubeModelSeeing A w J
def _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsModelNearClassOfCube : Prop := ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (m : ℕ), A.CodimLE m → A.ExistsIdealSeeingOfSmaller m 0 → ∀ w ∈ A.F.link, ∀ J, A.IsStable J → _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.HasCubeModelSeeing A w J →
  ∃ I, A.IsStable I ∧ ∀ w' ∈ A.levelSet w, HasNeighborhoodOnLink A.F (A.ModelBoundsTaylorNorm I J) w'
def _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.AllChartsOfCubeLocalUniformization : Prop := ∀ n, _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.LocalPrincipalizationOrCube k n → _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.HasLocalDominatingModelsUpToDim k n
end Desingularization.SemistableReduction.SingularLocusIdeals
