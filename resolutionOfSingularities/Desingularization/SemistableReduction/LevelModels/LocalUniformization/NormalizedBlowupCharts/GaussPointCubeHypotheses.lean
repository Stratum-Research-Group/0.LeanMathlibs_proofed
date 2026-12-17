import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.CellDecompositions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

def ExistsCenterOfGaussPointOnCube : Prop := ∀ (A₀ Ac : LocalizedFrame vk) (ι : Type) [Fintype ι] (ic : A₀.K →ₐ[k] Ac.K) (μ : ι → Ac.K) η Ξ J₀ Q,
  GaussPointLocalData A₀ Ac ic μ η Ξ J₀ Q → (∀ r ∈ Q, ∀ ζ, IsGaussExtension ic μ r η ζ → ¬ IsInvariantUnderUnitBalls Ac Ξ ζ) → ∀ (X : CellDecomposition A₀ Ac ic μ η Ξ Q)
  (A₁ : LocalizedFrame vk) (i₁ : A₀.K →ₐ[k] A₁.K) (v : X.Γ × ι → A₁.K) (η₁ : A₁.Point) (κ : X.Γ → (Ac.K →ₐ[k] A₁.K)),
  IsCube A₀ A₁ i₁ v (fun _ => 1) → IsGaussExtension i₁ v (fun a => X.r a.1 a.2) η η₁ →
  (∀ γ f, κ γ (ic f) = i₁ f) → (∀ γ b, κ γ (μ b) = v (γ, b)) →
  ∃ (s : IdealSheaf vk A₁.K) (R : Subalgebra vk.integer A₁.K) (px : A₀.K) (l : List (LocalPresentation vk A₁.K)),
    A₁.IsStableIdeal s ∧ IsCenterOnModel A₁.F s η₁ R ∧ A₁.boundaryIdeal R = span R {i₁ px} ∧ A₁.c.IsPresentationWordAt R (A₁.c.tor :: l) ∧
    IsPrincipalAt (pullback A₁.variety (pullbackIdeal i₁ A₀.variety J₀)) R ∧ (∀ d ∈ X.S, IsPrincipalAt (pullback A₁.variety (pullbackIdeal i₁ A₀.variety (X.J d))) R) ∧
    IsGaussPoint A₁ η₁ ∧ A₁.idealNorm A₁.F.π η₁ < 1 ∧ (∀ q ∈ l, ¬ IsUnitIn R q.T ∧ q.T ∈ R) ∧ Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous A₀.F.G px ∧
    (∀ a, v a ∈ R) ∧ (∃ A, GlobalPrincipalization.IsAffineChart A ∧ A₁.F.G.IsHomogeneousSubalgebra A ∧ R ∈ spec A) ∧
    ∀ γ, (∀ f ∈ (X.C γ).R, κ γ f ∈ R) ∧
      (∃ A, GlobalPrincipalization.IsAffineChart A ∧ Ac.F.G.IsHomogeneousSubalgebra A ∧ (X.C γ).R ∈ spec A) ∧
      ic px ∈ (X.C γ).R ∧ (∀ b, μ b ∈ (X.C γ).R ∧ ic px / μ b ∈ (X.C γ).R) ∧
      radical (X.C γ).R {ic px} = radical (X.C γ).R {algebraMap k Ac.K (X.C γ).ϖ * ∏ j, (X.C γ).x' j} ∧
      ∃ (T : Set A₁.K) (j : A₁.K) (N : ℕ), T.Finite ∧
        j ∈ Algebra.adjoin vk.integer (κ γ '' ((X.C γ).R : Set Ac.K) ∪ Set.range v) ∧ j ≠ 0 ∧ (i₁ px * ∏ a, v a) ^ N / j ∈ R ∧
        (∀ g ∈ T, ∃ n : ℕ, j ^ n * g ∈ Algebra.adjoin vk.integer (κ γ '' ((X.C γ).R : Set Ac.K) ∪ Set.range v)) ∧
        IsLocalizationOf (Algebra.adjoin vk.integer (κ γ '' ((X.C γ).R : Set Ac.K) ∪ Set.range v ∪ T)) R

def PresentationChainMapsCoeffsIntoCellAdjoin : Prop := ∀ (A₀ Ac : LocalizedFrame vk) (ι : Type) [Fintype ι] (ic : A₀.K →ₐ[k] Ac.K) (μ : ι → Ac.K) η Ξ J₀ Q,
  GaussPointLocalData A₀ Ac ic μ η Ξ J₀ Q → ∀ (X : CellDecomposition A₀ Ac ic μ η Ξ Q)
  (A₁ : LocalizedFrame vk) (i₁ : A₀.K →ₐ[k] A₁.K) (v : X.Γ × ι → A₁.K) (η₁ : A₁.Point) (κ : X.Γ → (Ac.K →ₐ[k] A₁.K)),
  IsCube A₀ A₁ i₁ v (fun _ => 1) → IsGaussExtension i₁ v (fun a => X.r a.1 a.2) η η₁ →
  (∀ γ f, κ γ (ic f) = i₁ f) → (∀ γ b, κ γ (μ b) = v (γ, b)) →
  ∀ (s : IdealSheaf vk A₁.K) (R : Subalgebra vk.integer A₁.K) (l : List (LocalPresentation vk A₁.K)), A₁.IsStableIdeal s → IsCenterOnModel A₁.F s η₁ R →
  A₁.c.IsPresentationWordAt R (A₁.c.tor :: l) → (∀ γ, ∀ f ∈ (X.C γ).R, κ γ f ∈ R) → ∀ γ, ∀ q ∈ l,
    MapsCoeffsInto q.τ (Algebra.adjoin vk.integer (κ γ '' ((X.C γ).R : Set Ac.K) ∪ Set.range v)) ∧
    (∀ i, ScalesByUnit (Algebra.adjoin vk.integer (κ γ '' ((X.C γ).R : Set Ac.K) ∪ Set.range v)) q.τ (κ γ ((X.C γ).x i))) ∧
    ∀ a, q.τ (v a) = C (v a)

def DeformationFixesTorusInvariantSeminorm : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {j : ℕ} {σ : Type} [Finite σ] (G : TorusGrading vk K j)
  (tor : LocalPresentation vk K) (t : PowerSeriesHom vk K σ) (η : SeminormPoint vk K) (A R : Subalgebra vk.integer K), Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsTorusPresentation G tor → IsDeformationMap t →
  (∀ f, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous G f → ScalesByUnit (⊥ : Subalgebra vk.integer K) t f) → IsInvariantUnderUnitPolydisc η tor.τ → G.IsHomogeneousSubalgebra A → R ∈ spec A → η.HasCenter R →
  IsLocalizationOf R η.R → IsInvariantUnderUnitPolydisc η t

def MonomialOfRadicalEqBoundary : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {η : SeminormPoint vk K} (C : FramedSemistableRing η) (p m : K), p ∈ C.R → p ≠ 0 →
  radical C.R {p} = radical C.R {algebraMap k K C.ϖ * ∏ j, C.x' j} → m ∈ C.R → m ≠ 0 → p / m ∈ C.R →
  C.IsMonomial p ∧ (∃ n : ℕ, p ^ n / ((∏ i, C.x i) * ∏ j, C.x' j) ∈ C.R) ∧ C.IsMonomial m
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
