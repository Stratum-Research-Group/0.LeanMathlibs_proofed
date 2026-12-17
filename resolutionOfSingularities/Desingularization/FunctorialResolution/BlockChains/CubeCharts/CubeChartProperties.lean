import Desingularization.SemistableReduction.CubeCharts.CubeChartProperties
import Desingularization.FunctorialResolution.BlockChains.PolydiscInvariance.CubeCellDecomposition
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

def _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart : Prop := ∀ (A₀ Ac : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (ι : Type) [Fintype ι] (ic : A₀.K →ₐ[k] Ac.K) (μ : ι → Ac.K) η Ξ J₀ Q,
  _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeHypotheses A₀ Ac ic μ η Ξ J₀ Q → (∀ r ∈ Q, ∀ ζ, IsGaussExtension ic μ r η ζ → ¬ _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.IsInvariantUnderUnitBall Ac Ξ ζ) → ∀ (X : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CellDecomposition A₀ Ac ic μ η Ξ Q)
  (A₁ : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i₁ : A₀.K →ₐ[k] A₁.K) (v : X.Γ × ι → A₁.K) (η₁ : A₁.Point) (κ : X.Γ → (Ac.K →ₐ[k] A₁.K)),
  _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A₀ A₁ i₁ v (fun _ => 1) → IsGaussExtension i₁ v (fun a => X.r a.1 a.2) η η₁ →
  (∀ γ f, κ γ (ic f) = i₁ f) → (∀ γ b, κ γ (μ b) = v (γ, b)) →
  ∃ (s : Desingularization.LogRegularModels.IdealSheaf k A₁.K) (R : Subalgebra k A₁.K) (px : A₀.K) (l : List (LocalPresentation k A₁.K)),
    A₁.IsStable s ∧ IsCenterOnNormalizedBlowup A₁.F s η₁ R ∧ A₁.uniformizerIdeal R = Desingularization.LogRegularModels.spanIn R {i₁ px} ∧ A₁.c.IsPresentationWordAt R (A₁.c.tor :: l) ∧
    IsPrincipalAt (Desingularization.LogRegularModels.pullback A₁.space (pullAlong i₁ A₀.space J₀)) R ∧ (∀ d ∈ X.S, IsPrincipalAt (Desingularization.LogRegularModels.pullback A₁.space (pullAlong i₁ A₀.space (X.J d))) R) ∧
    _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.IsGaussPoint A₁ η₁ ∧ A₁.idealNorm A₁.F.π η₁ < 1 ∧ (∀ q ∈ l, ¬ Desingularization.LogRegularModels.IsUnitIn R q.T ∧ q.T ∈ R) ∧ Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous A₀.F.G px ∧
    (∀ a, v a ∈ R) ∧ (∃ A, Desingularization.LogRegularModels.IsAffineChart A ∧ A₁.F.G.IsInvariant A ∧ R ∈ Desingularization.LogRegularModels.spec A) ∧
    ∀ γ, (∀ f ∈ (X.C γ).R, κ γ f ∈ R) ∧
      (∃ A, Desingularization.LogRegularModels.IsAffineChart A ∧ Ac.F.G.IsInvariant A ∧ (X.C γ).R ∈ Desingularization.LogRegularModels.spec A) ∧
      ic px ∈ (X.C γ).R ∧ (∀ b, μ b ∈ (X.C γ).R ∧ ic px / μ b ∈ (X.C γ).R) ∧
      Desingularization.LogRegularModels.radical (X.C γ).R {ic px} = Desingularization.LogRegularModels.radical (X.C γ).R {∏ i, (X.C γ).x i} ∧
      ∃ (T : Set A₁.K) (j : A₁.K) (N : ℕ), T.Finite ∧
        j ∈ Algebra.adjoin k (κ γ '' ((X.C γ).R : Set Ac.K) ∪ Set.range v) ∧ j ≠ 0 ∧ (i₁ px * ∏ a, v a) ^ N / j ∈ R ∧
        (∀ g ∈ T, ∃ n : ℕ, j ^ n * g ∈ Algebra.adjoin k (κ γ '' ((X.C γ).R : Set Ac.K) ∪ Set.range v)) ∧
        IsLocalizationOf (Algebra.adjoin k (κ γ '' ((X.C γ).R : Set Ac.K) ∪ Set.range v ∪ T)) R

def _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ChainPreservesAdjoinCube : Prop := ∀ (A₀ Ac : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (ι : Type) [Fintype ι] (ic : A₀.K →ₐ[k] Ac.K) (μ : ι → Ac.K) η Ξ J₀ Q,
  _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CubeHypotheses A₀ Ac ic μ η Ξ J₀ Q → ∀ (X : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.CellDecomposition A₀ Ac ic μ η Ξ Q)
  (A₁ : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i₁ : A₀.K →ₐ[k] A₁.K) (v : X.Γ × ι → A₁.K) (η₁ : A₁.Point) (κ : X.Γ → (Ac.K →ₐ[k] A₁.K)),
  _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube A₀ A₁ i₁ v (fun _ => 1) → IsGaussExtension i₁ v (fun a => X.r a.1 a.2) η η₁ →
  (∀ γ f, κ γ (ic f) = i₁ f) → (∀ γ b, κ γ (μ b) = v (γ, b)) →
  ∀ (s : Desingularization.LogRegularModels.IdealSheaf k A₁.K) (R : Subalgebra k A₁.K) (l : List (LocalPresentation k A₁.K)), A₁.IsStable s → IsCenterOnNormalizedBlowup A₁.F s η₁ R →
  A₁.c.IsPresentationWordAt R (A₁.c.tor :: l) → (∀ γ, ∀ f ∈ (X.C γ).R, κ γ f ∈ R) → ∀ γ, ∀ q ∈ l,
    PreservesCoeffs q.τ (Algebra.adjoin k (κ γ '' ((X.C γ).R : Set Ac.K) ∪ Set.range v)) ∧
    (∀ i, MapsToUnitMultiple (Algebra.adjoin k (κ γ '' ((X.C γ).R : Set Ac.K) ∪ Set.range v)) q.τ (κ γ ((X.C γ).x i))) ∧
    ∀ a, q.τ (v a) = C (v a)

end Desingularization.SemistableReduction.CubeTranslations
