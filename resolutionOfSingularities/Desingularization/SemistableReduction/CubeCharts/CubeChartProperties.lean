import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PolydiscInvariance.CubeCellDecomposition
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

def ExistsCubePointChart : Prop := ∀ (A₀ Ac : LocalizedFrame k) (ι : Type) [Fintype ι] (ic : A₀.K →ₐ[k] Ac.K) (μ : ι → Ac.K) η Ξ J₀ Q,
  CubeHypotheses A₀ Ac ic μ η Ξ J₀ Q → (∀ r ∈ Q, ∀ ζ, IsGaussExtension ic μ r η ζ → ¬ IsInvariantUnderUnitBall Ac Ξ ζ) → ∀ (X : CellDecomposition A₀ Ac ic μ η Ξ Q)
  (A₁ : LocalizedFrame k) (i₁ : A₀.K →ₐ[k] A₁.K) (v : X.Γ × ι → A₁.K) (η₁ : A₁.Point) (κ : X.Γ → (Ac.K →ₐ[k] A₁.K)),
  IsCube A₀ A₁ i₁ v (fun _ => 1) → IsGaussExtension i₁ v (fun a => X.r a.1 a.2) η η₁ →
  (∀ γ f, κ γ (ic f) = i₁ f) → (∀ γ b, κ γ (μ b) = v (γ, b)) →
  ∃ (s : Desingularization.LogRegularModels.IdealSheaf k A₁.K) (R : Subalgebra k A₁.K) (px : A₀.K) (l : List (LocalPresentation k A₁.K)),
    A₁.IsStable s ∧ IsCenterOnNormalizedBlowup A₁.F s η₁ R ∧ A₁.uniformizerIdeal R = Desingularization.LogRegularModels.spanIn R {i₁ px} ∧ A₁.c.IsPresentationWordAt R (A₁.c.tor :: l) ∧
    IsPrincipalAt (Desingularization.LogRegularModels.pullback A₁.space (pullAlong i₁ A₀.space J₀)) R ∧ (∀ d ∈ X.S, IsPrincipalAt (Desingularization.LogRegularModels.pullback A₁.space (pullAlong i₁ A₀.space (X.J d))) R) ∧
    IsGaussPoint A₁ η₁ ∧ A₁.idealNorm A₁.F.π η₁ < 1 ∧ (∀ q ∈ l, ¬ Desingularization.LogRegularModels.IsUnitIn R q.T ∧ q.T ∈ R) ∧ Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous A₀.F.G px ∧
    (∀ a, v a ∈ R) ∧ (∃ A, Desingularization.LogRegularModels.IsAffineChart A ∧ A₁.F.G.IsInvariant A ∧ R ∈ Desingularization.LogRegularModels.spec A) ∧
    ∀ γ, (∀ f ∈ (X.C γ).R, κ γ f ∈ R) ∧
      (∃ A, Desingularization.LogRegularModels.IsAffineChart A ∧ Ac.F.G.IsInvariant A ∧ (X.C γ).R ∈ Desingularization.LogRegularModels.spec A) ∧
      ic px ∈ (X.C γ).R ∧ (∀ b, μ b ∈ (X.C γ).R ∧ ic px / μ b ∈ (X.C γ).R) ∧
      Desingularization.LogRegularModels.radical (X.C γ).R {ic px} = Desingularization.LogRegularModels.radical (X.C γ).R {∏ i, (X.C γ).x i} ∧
      ∃ (T : Set A₁.K) (j : A₁.K) (N : ℕ), T.Finite ∧
        j ∈ Algebra.adjoin k (κ γ '' ((X.C γ).R : Set Ac.K) ∪ Set.range v) ∧ j ≠ 0 ∧ (i₁ px * ∏ a, v a) ^ N / j ∈ R ∧
        (∀ g ∈ T, ∃ n : ℕ, j ^ n * g ∈ Algebra.adjoin k (κ γ '' ((X.C γ).R : Set Ac.K) ∪ Set.range v)) ∧
        IsLocalizationOf (Algebra.adjoin k (κ γ '' ((X.C γ).R : Set Ac.K) ∪ Set.range v ∪ T)) R

def ChainPreservesAdjoinCube : Prop := ∀ (A₀ Ac : LocalizedFrame k) (ι : Type) [Fintype ι] (ic : A₀.K →ₐ[k] Ac.K) (μ : ι → Ac.K) η Ξ J₀ Q,
  CubeHypotheses A₀ Ac ic μ η Ξ J₀ Q → ∀ (X : CellDecomposition A₀ Ac ic μ η Ξ Q)
  (A₁ : LocalizedFrame k) (i₁ : A₀.K →ₐ[k] A₁.K) (v : X.Γ × ι → A₁.K) (η₁ : A₁.Point) (κ : X.Γ → (Ac.K →ₐ[k] A₁.K)),
  IsCube A₀ A₁ i₁ v (fun _ => 1) → IsGaussExtension i₁ v (fun a => X.r a.1 a.2) η η₁ →
  (∀ γ f, κ γ (ic f) = i₁ f) → (∀ γ b, κ γ (μ b) = v (γ, b)) →
  ∀ (s : Desingularization.LogRegularModels.IdealSheaf k A₁.K) (R : Subalgebra k A₁.K) (l : List (LocalPresentation k A₁.K)), A₁.IsStable s → IsCenterOnNormalizedBlowup A₁.F s η₁ R →
  A₁.c.IsPresentationWordAt R (A₁.c.tor :: l) → (∀ γ, ∀ f ∈ (X.C γ).R, κ γ f ∈ R) → ∀ γ, ∀ q ∈ l,
    PreservesCoeffs q.τ (Algebra.adjoin k (κ γ '' ((X.C γ).R : Set Ac.K) ∪ Set.range v)) ∧
    (∀ i, MapsToUnitMultiple (Algebra.adjoin k (κ γ '' ((X.C γ).R : Set Ac.K) ∪ Set.range v)) q.τ (κ γ ((X.C γ).x i))) ∧
    ∀ a, q.τ (v a) = C (v a)

def FixesSeminormOfScalesHomogeneous : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j : ℕ} {σ : Type} [Finite σ] (G : Desingularization.LogRegularModels.TorusGrading k K j)
  (tor : LocalPresentation k K) (t : SeriesAlgHom k K σ) (η : Desingularization.LogRegularModels.SeminormPoint k K) (A R : Subalgebra k K), IsTorusPresentation G tor → IsDeformation t →
  (∀ f, Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous G f → MapsToUnitMultiple (⊥ : Subalgebra k K) t f) → IsInvariantUnderUnitPolydisc η tor.τ → G.IsInvariant A → R ∈ Desingularization.LogRegularModels.spec A → η.HasCenter R →
  IsLocalizationOf R η.R → IsInvariantUnderUnitPolydisc η t

def IsMonomialOfRadicalEqBoundary : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {η : Desingularization.LogRegularModels.SeminormPoint k K} (C : LogCoordinateSystem η) (p m : K), p ∈ C.R → p ≠ 0 →
  Desingularization.LogRegularModels.radical C.R {p} = Desingularization.LogRegularModels.radical C.R {∏ i, C.x i} → m ∈ C.R → m ≠ 0 → p / m ∈ C.R →
  C.IsMonomial p ∧ p / ∏ i, C.x i ∈ C.R ∧ C.IsMonomial m
end Desingularization.SemistableReduction.CubeTranslations
