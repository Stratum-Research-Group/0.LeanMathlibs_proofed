import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.CellDecomposition
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

def ExistsCenterOfGaussPointOnCube : Prop := ∀ (A₀ Ac : LocalizedFrame k) (ι : Type) [Fintype ι] (ic : A₀.K →ₐ[k] Ac.K) (μ : ι → Ac.K) η Ξ J₀ Q,
  LocalHypotheses A₀ Ac ic μ η Ξ J₀ Q → (∀ r ∈ Q, ∀ ζ, IsGaussExtension ic μ r η ζ → ¬ IsInvariantUnderUnitBall Ac Ξ ζ) → ∀ (X : CellDecomposition A₀ Ac ic μ η Ξ Q)
  (A₁ : LocalizedFrame k) (i₁ : A₀.K →ₐ[k] A₁.K) (v : X.Γ × ι → A₁.K) (η₁ : A₁.Point) (κ : X.Γ → (Ac.K →ₐ[k] A₁.K)),
  IsCube A₀ A₁ i₁ v (fun _ => 1) → IsGaussExtension i₁ v (fun a => X.r a.1 a.2) η η₁ →
  (∀ γ f, κ γ (ic f) = i₁ f) → (∀ γ b, κ γ (μ b) = v (γ, b)) →
  ∃ (s : IdealSheaf k A₁.K) (R : Subalgebra k A₁.K) (px : A₀.K) (l : List (LocalPresentation k A₁.K)),
    A₁.IsStable s ∧ IsCenterOnBlowup A₁.F s η₁ R ∧ A₁.boundaryIdeal R = spanIn R {i₁ px} ∧ A₁.c.IsPresentationWordAt R (A₁.c.tor :: l) ∧
    IsPrincipalAt (pullback A₁.space (pullbackIdeal i₁ A₀.space J₀)) R ∧ (∀ d ∈ X.S, IsPrincipalAt (pullback A₁.space (pullbackIdeal i₁ A₀.space (X.J d))) R) ∧
    IsGaussPoint A₁ η₁ ∧ A₁.idealNorm A₁.F.π η₁ < 1 ∧ (∀ q ∈ l, ¬ IsUnitIn R q.T ∧ q.T ∈ R) ∧ Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous A₀.F.G px ∧
    (∀ a, v a ∈ R) ∧ (∃ A, GlobalPresentations.IsAffineChart A ∧ A₁.F.G.IsGradedSubalgebra A ∧ R ∈ spec A) ∧
    ∀ γ, (∀ f ∈ (X.C γ).R, κ γ f ∈ R) ∧
      (∃ A, GlobalPresentations.IsAffineChart A ∧ Ac.F.G.IsGradedSubalgebra A ∧ (X.C γ).R ∈ spec A) ∧
      ic px ∈ (X.C γ).R ∧ (∀ b, μ b ∈ (X.C γ).R ∧ ic px / μ b ∈ (X.C γ).R) ∧
      radicalIn (X.C γ).R {ic px} = radicalIn (X.C γ).R {∏ i, (X.C γ).x i} ∧
      ∃ (T : Set A₁.K) (j : A₁.K) (N : ℕ), T.Finite ∧
        j ∈ Algebra.adjoin k (κ γ '' ((X.C γ).R : Set Ac.K) ∪ Set.range v) ∧ j ≠ 0 ∧ (i₁ px * ∏ a, v a) ^ N / j ∈ R ∧
        (∀ g ∈ T, ∃ n : ℕ, j ^ n * g ∈ Algebra.adjoin k (κ γ '' ((X.C γ).R : Set Ac.K) ∪ Set.range v)) ∧
        IsLocalizationOf (Algebra.adjoin k (κ γ '' ((X.C γ).R : Set Ac.K) ∪ Set.range v ∪ T)) R

def ChainPreservesChartAdjoin : Prop := ∀ (A₀ Ac : LocalizedFrame k) (ι : Type) [Fintype ι] (ic : A₀.K →ₐ[k] Ac.K) (μ : ι → Ac.K) η Ξ J₀ Q,
  LocalHypotheses A₀ Ac ic μ η Ξ J₀ Q → ∀ (X : CellDecomposition A₀ Ac ic μ η Ξ Q)
  (A₁ : LocalizedFrame k) (i₁ : A₀.K →ₐ[k] A₁.K) (v : X.Γ × ι → A₁.K) (η₁ : A₁.Point) (κ : X.Γ → (Ac.K →ₐ[k] A₁.K)),
  IsCube A₀ A₁ i₁ v (fun _ => 1) → IsGaussExtension i₁ v (fun a => X.r a.1 a.2) η η₁ →
  (∀ γ f, κ γ (ic f) = i₁ f) → (∀ γ b, κ γ (μ b) = v (γ, b)) →
  ∀ (s : IdealSheaf k A₁.K) (R : Subalgebra k A₁.K) (l : List (LocalPresentation k A₁.K)), A₁.IsStable s → IsCenterOnBlowup A₁.F s η₁ R →
  A₁.c.IsPresentationWordAt R (A₁.c.tor :: l) → (∀ γ, ∀ f ∈ (X.C γ).R, κ γ f ∈ R) → ∀ γ, ∀ q ∈ l,
    Preserves q.τ (Algebra.adjoin k (κ γ '' ((X.C γ).R : Set Ac.K) ∪ Set.range v)) ∧
    (∀ i, IsUnitMultiple (Algebra.adjoin k (κ γ '' ((X.C γ).R : Set Ac.K) ∪ Set.range v)) q.τ (κ γ ((X.C γ).x i))) ∧
    ∀ a, q.τ (v a) = C (v a)

def ScalingMoveFixesTorusSeminorm : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j : ℕ} {σ : Type} [Finite σ] (G : TorusGrading k K j)
  (tor : LocalPresentation k K) (t : PowerSeriesHom k K σ) (η : SeminormPoint k K) (A R : Subalgebra k K), IsTorusPresentation G tor → IsConstantCoeffSection t →
  (∀ f, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous G f → IsUnitMultiple (⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) t f) → IsInvariantUnderUnitPolydisc η tor.τ → G.IsGradedSubalgebra A → R ∈ spec A → η.HasCenterOn R →
  IsLocalizationOf R η.R → IsInvariantUnderUnitPolydisc η t

def MonomialOfRadicalEqBoundary : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {η : SeminormPoint k K} (C : LogRegularLocalRing η) (p m : K), p ∈ C.R → p ≠ 0 →
  radicalIn C.R {p} = radicalIn C.R {∏ i, C.x i} → m ∈ C.R → m ≠ 0 → p / m ∈ C.R →
  C.IsMonomial p ∧ p / ∏ i, C.x i ∈ C.R ∧ C.IsMonomial m
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
