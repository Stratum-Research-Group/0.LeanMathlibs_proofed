import Desingularization.SemistableReduction.LocalDominatingModels.PointwiseOrderReduction
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.NormCalculus
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

namespace LocalizedFrame
def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame.PointwiseRelativeExtension (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) : Prop := ∀ (J a b I₀ : Desingularization.LogRegularModels.IdealSheaf k A.K) (x' x : ℝ), A.IsStable J → A.IsStable a → A.IsStable b → A.IsStable I₀ → x' < x →
  ∃ I, A.IsStable I ∧ ∀ w ∈ A.F.link, (A.logNorm a w - A.logNorm b w ≤ x → A.ModelBoundsTaylorNorm I₀ J w ∧ A.ModelBoundsTaylorNorm I₀ a w ∧ A.ModelBoundsTaylorNorm I₀ b w) →
    A.ModelBoundsTaylorNorm I J w ∧ (A.logNorm a w - A.logNorm b w ≤ x' → A.BoundsMutually I I₀ w)
end LocalizedFrame

def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOverWall (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (M : ℕ) (a b : Desingularization.LogRegularModels.IdealSheaf k A.K) (u : B.Point) (w : A.Point) : Prop :=
  u ∈ B.F.tube B.space ∧ w ∈ A.F.tube A.space ∧ IsRestriction i u w ∧ u.v μ ^ M * A.idealNorm b w = A.idealNorm a w

def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOverWallDominatingIdeals (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (M : ℕ) (a b : Desingularization.LogRegularModels.IdealSheaf k A.K) (Ξ : Desingularization.LogRegularModels.IdealSheaf k B.K) (u : B.Point) (w : A.Point) :
    Prop := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOverWall A B i μ M a b u w ∧ B.ModelBoundsTaylorNorm Ξ (pullAlong i A.space a) u ∧ B.ModelBoundsTaylorNorm Ξ (pullAlong i A.space b) u

def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsSlice (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (M : ℕ) (a b : Desingularization.LogRegularModels.IdealSheaf k A.K) (Ξ : Desingularization.LogRegularModels.IdealSheaf k B.K) (r : Desingularization.LogRegularModels.IdealSheaf k A.K) : Prop :=
  A.IsStable r ∧ ∀ u w, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOverWallDominatingIdeals A B i μ M a b Ξ u w → A.ModelBoundsTaylorNorm r a w ∧ A.ModelBoundsTaylorNorm r b w ∧ B.ModelBoundsTaylorNorm (pullAlong i A.space r) Ξ u ∧
    ((u.v μ = 1 ∨ ∃ s, A.IsStable s ∧ Ξ = pullAlong i A.space s ∧ IsLogRegularAtCenterOnBlowup A.F s w) → B.ModelBoundsTaylorNorm Ξ (pullAlong i A.space r) u)

structure _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsRadiusFunction (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (s : Desingularization.LogRegularModels.IdealSheaf k A.K) (V : Desingularization.LogRegularModels.Model k A.K) (H a b c : Desingularization.LogRegularModels.IdealSheaf k A.K) (M e : ℕ) : Prop where
  st : A.IsStable s ∧ A.IsStable H ∧ A.IsStable a ∧ A.IsStable b ∧ A.IsStable c
  pos : 0 < M
  op : Desingularization.LogRegularModels.IsOpenSubspace V (Desingularization.LogRegularModels.normalizedBlowup A.space s)
  inv : A.F.G.IsCoveredByInvariantCharts V
  top : ⊤ ∈ V
  good : ∀ y ∈ V, Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal y
  num : ∀ w ∈ A.F.tube V, ∀ Λ : ℝ, 0 ≤ Λ → Λ ^ M * A.idealNorm b w = A.idealNorm a w → Λ ≤ 1 ∧
    ballSup A.F s a Λ w ≤ A.idealNorm a w ∧ ballSup A.F s b Λ w ≤ A.idealNorm b w ∧ ballSup A.F s c Λ w ≤ A.idealNorm c w ∧
    ballSup A.F s H Λ w = A.idealNorm c w * Λ ^ e ∧ (∀ r, Λ < r → r ≤ 1 → ballSup A.F s H Λ w < ballSup A.F s H r w) ∧
    (Λ = 1 → IsPrincipalAtCenterOnBlowup A.F s a w ∧ IsPrincipalAtCenterOnBlowup A.F s b w ∧ IsPrincipalAtCenterOnBlowup A.F s c w)

def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.roundIdeal (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (T : B.K) (s a b c : Desingularization.LogRegularModels.IdealSheaf k A.K) (M : ℕ) : Desingularization.LogRegularModels.IdealSheaf k B.K :=
  mulIdeal (pullAlong i A.space s) (mulIdeal (pullAlong i A.space (mulIdeal a (mulIdeal b c))) (wallIdeal i A.space T M a b))

def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.roundSpace (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (T : B.K) (s : Desingularization.LogRegularModels.IdealSheaf k A.K) (V : Desingularization.LogRegularModels.Model k A.K) (a b c : Desingularization.LogRegularModels.IdealSheaf k A.K) (M : ℕ) :
    Desingularization.LogRegularModels.Model k B.K :=
  {z ∈ Desingularization.LogRegularModels.normalizedBlowup B.space (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.roundIdeal A B i T s a b c M) | (∃ y ∈ V, Desingularization.LogRegularModels.Dominates z (y.map i)) ∧ IsOnWall i A.space T M a b z}

structure _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsRoundConstruction (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (T : B.K) (N : ℕ) (s : Desingularization.LogRegularModels.IdealSheaf k A.K) (V : Desingularization.LogRegularModels.Model k A.K)
    (H a b c : Desingularization.LogRegularModels.IdealSheaf k A.K) (M e : ℕ) (C : Desingularization.LogRegularModels.TorusInvariantPair k B.K B.j) (c₀ c₁ : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain C C.X) : Prop where
  rad : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsRadiusFunction A s V H a b c M e
  X_eq : C.X = _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.roundSpace A B i T s V a b c M
  pp : IsPrincipalUniformizer C
  set : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsBallLocalization A B i T N s V C c₀ (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.roundIdeal A B i T s a b c M)
  app : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.AppendsBallFamily (A := A) i T V c₀ c₁

noncomputable def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.gammaRadius (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (s I : Desingularization.LogRegularModels.IdealSheaf k A.K) (ν : ℕ) (w : A.Point) : ℝ :=
  sSup {t | ∃ n < ν, t = (maxDerivNorm A.F s I n w / ballSup A.F s I 1 w) ^ ((1:ℝ) / (ν - n : ℕ))}

namespace LocalizedFrame
def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame.PointwiseOrderReduction (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (ν : ℕ) : Prop := ∀ (n : ℕ) (a b I s₀ : Desingularization.LogRegularModels.IdealSheaf k A.K) (s : Fin n → Desingularization.LogRegularModels.IdealSheaf k A.K) (x' x : ℝ),
  A.IsStable a → A.IsStable b → A.IsStable I → A.IsStable s₀ → (∀ l, A.IsStable (s l)) → x' < x →
  let O : Desingularization.LogRegularModels.IdealSheaf k A.K → A.Point → Prop := fun s w => A.ModelBoundsTaylorNorm s a w ∧ A.ModelBoundsTaylorNorm s b w ∧ maxDerivNorm A.F s I ν w = ballSup A.F s I 1 w;
  let Out : Desingularization.LogRegularModels.IdealSheaf k A.K → Desingularization.LogRegularModels.IdealSheaf k A.K → A.Point → Prop := fun s t w =>
    A.ModelBoundsTaylorNorm t I w ∧ A.ModelBoundsTaylorNorm t s w ∧ (A.ModelBoundsTaylorNorm s I w → A.ModelBoundsTaylorNorm s t w);
  ∃ (t₀ : Desingularization.LogRegularModels.IdealSheaf k A.K) (t : Fin n → Desingularization.LogRegularModels.IdealSheaf k A.K), A.IsStable t₀ ∧ (∀ l, A.IsStable (t l)) ∧ ∀ w ∈ A.F.link, (O s₀ w → Out s₀ t₀ w) ∧
    ∀ l, O (s l) w → (A.logNorm a w - A.logNorm b w ≤ x → A.BoundsMutually (s l) s₀ w) →
      Out (s l) (t l) w ∧ (A.logNorm a w - A.logNorm b w ≤ x' → A.BoundsMutually (t l) t₀ w)
end LocalizedFrame

variable (k)
def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseRelativeExtensionOfUniform : Prop := ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (m : ℕ), A.CodimLE m → (∀ B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k, B.effectiveDim = A.effectiveDim → B.CodimLE m → B.ExistsIdealSeeingOnRegion) → A.PointwiseRelativeExtension

def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSimultaneousSlices : Prop := ∀ (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (N M n : ℕ) (a₀ b₀ : Desingularization.LogRegularModels.IdealSheaf k A.K) (Ξ₀ : Desingularization.LogRegularModels.IdealSheaf k B.K)
  (a b : Fin n → Desingularization.LogRegularModels.IdealSheaf k A.K) (Ξ : Fin n → Desingularization.LogRegularModels.IdealSheaf k B.K), _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i μ N → 0 < M → A.IsStable a₀ → A.IsStable b₀ → B.IsStable Ξ₀ →
  (∀ l, A.IsStable (a l) ∧ A.IsStable (b l) ∧ B.IsStable (Ξ l)) → ∃ (r₀ : Desingularization.LogRegularModels.IdealSheaf k A.K) (r : Fin n → Desingularization.LogRegularModels.IdealSheaf k A.K),
    _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsSlice A B i μ M a₀ b₀ Ξ₀ r₀ ∧ ∀ l, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsSlice A B i μ M (a l) (b l) (Ξ l) (r l) ∧ ∀ u w,
      _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOverWallDominatingIdeals A B i μ M a₀ b₀ Ξ₀ u w → _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOverWallDominatingIdeals A B i μ M (a l) (b l) (Ξ l) u w → B.BoundsMutually (Ξ l) Ξ₀ u → A.BoundsMutually (r l) r₀ w

def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsSliceAtWallPoint : Prop := ∀ (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (N M : ℕ) (a b s₁ s₂ : Desingularization.LogRegularModels.IdealSheaf k A.K) (Ξ : Desingularization.LogRegularModels.IdealSheaf k B.K),
  _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i μ N → 0 < M → A.IsStable a → A.IsStable b → A.IsStable s₁ → A.IsStable s₂ → B.IsStable Ξ → ∃ r, A.IsStable r ∧ ∀ u w,
    _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOverWallDominatingIdeals A B i μ M a b Ξ u w → (∀ J, A.IsStable J → B.ModelBoundsTaylorNorm Ξ (pullAlong i A.space J) u → A.ModelBoundsTaylorNorm r J w) ∧
      ∀ s, (s = s₁ ∨ s = s₂) → IsLogRegularAtCenterOnBlowup A.F s w → B.BoundsMutually Ξ (pullAlong i A.space s) u → A.BoundsMutually r s w

def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim : Prop := ∀ (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) i T N s V H a b c M e m, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i T N → _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsRadiusFunction A s V H a b c M e →
  A.CodimLE (m + 1) → ∃ (C : Desingularization.LogRegularModels.TorusInvariantPair k B.K B.j) (c₀ c₁ : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain C C.X), _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsRoundConstruction A B i T N s V H a b c M e C c₀ c₁ ∧
    ∀ u ∈ C.tube C.X, c₁.CodimLE C.X u m

def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundTubeDescription : Prop := ∀ (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) i T N s V H a b c M e C c₀ c₁, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsRoundConstruction A B i T N s V H a b c M e C c₀ c₁ →
  C.G = B.F.G ∧ C.link = B.F.link ∩ C.tube C.X ∧
  (∀ u, u ∈ C.tube C.X ↔ ∃ w ∈ A.F.tube V, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOverWall A B i T M a b u w) ∧
  (∀ J', B.IsStable J' → (∀ z ∈ C.X, IsPrincipalAt (Desingularization.LogRegularModels.pullback B.space J') z) → c₁.IsStable C.X (Desingularization.LogRegularModels.pullback B.space J')) ∧
  (∀ J', B.F.IsAdmissibleIdeal B.space J' → ∀ u ∈ C.tube C.X, Desingularization.LogRegularModels.idealNorm C.X (Desingularization.LogRegularModels.pullback B.space J') u = B.idealNorm J' u) ∧
  (∀ g, A.F.IsAdmissibleIdeal A.space g → (∀ y ∈ V, IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space g) y) → ∀ z ∈ C.X, IsPrincipalAt (Desingularization.LogRegularModels.pullback B.space (pullAlong i A.space g)) z) ∧
  ∀ u ∈ C.tube C.X, ∀ z, (z ∈ C.X ∧ u.HasCenter z ↔ IsCenterOnNormalizedBlowup B.F (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.roundIdeal A B i T s a b c M) u z) ∧
    (z ∈ C.X ∧ u.HasCenter z ↔ IsCenterOnNormalizedBlowup C (fun R => (R : Set B.K)) u z)

def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube : Prop := ∀ (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) i T N s V H a b c M e C c₀ c₁, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsRoundConstruction A B i T N s V H a b c M e C c₀ c₁ →
  ∀ σ, c₁.IsStable C.X σ → ∃ σ', B.IsStable σ' ∧ ∀ u ∈ C.tube C.X, (∀ R, IsCenterOnNormalizedBlowup C σ u R ↔ IsCenterOnNormalizedBlowup B.F σ' u R) ∧
    (IsLogRegularAtCenterOnBlowup C σ u ↔ IsLogRegularAtCenterOnBlowup B.F σ' u) ∧ (∀ σ₂, c₀.IsStable C.X σ₂ → BoundsMutually C σ σ₂ u → ∀ σ₂', B.IsStable σ₂' →
      (∀ R, IsCenterOnNormalizedBlowup C σ₂ u R ↔ IsCenterOnNormalizedBlowup B.F σ₂' u R) → B.BoundsMutually σ' σ₂' u) ∧
    (IsLogRegularAtCenterOnBlowup C σ u → B.ModelBoundsTaylorNorm σ' (pullAlong i A.space s) u ∧ B.ModelBoundsTaylorNorm σ' (pullAlong i A.space a) u ∧ B.ModelBoundsTaylorNorm σ' (pullAlong i A.space b) u ∧
      (u.v T = 1 → B.ModelBoundsTaylorNorm (pullAlong i A.space s) σ' u) ∧
      ∀ w, IsRestriction i u w → ∀ n < e, maxDerivNorm A.F s H n w * u.v T ^ n = A.idealNorm c w * u.v T ^ e →
        maxDerivNorm B.F σ' (pullAlong i A.space H) (e - 1) u = ballSup B.F σ' (pullAlong i A.space H) 1 u)

def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundTransportsToOverlap : Prop := ∀ (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) i T N s₀ V₀ C₀ c₀ J₀ (c₀' : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain C₀ C₀.X) s₁ V₁ C₁ c₁ J₁ (c₁' : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain C₁ C₁.X),
  _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsBallLocalization A B i T N s₀ V₀ C₀ c₀ J₀ → _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.AppendsBallFamily (A := A) i T V₀ c₀ c₀' → _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsBallLocalization A B i T N s₁ V₁ C₁ c₁ J₁ →
  _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.AppendsBallFamily (A := A) i T V₁ c₁ c₁' → ⊤ ∈ V₀ → ⊤ ∈ V₁ → ∀ σ, c₀'.IsStable C₀.X σ → ∃ τ, c₁'.IsStable C₁.X τ ∧
    ∀ z ∈ C₀.X ∩ C₁.X, (∃ y ∈ V₀ ∩ V₁, Desingularization.LogRegularModels.Dominates z (y.map i)) → ∀ u ∈ B.F.tube {z}, ∀ R, IsCenterOnNormalizedBlowup C₁ τ u R ↔ IsCenterOnNormalizedBlowup C₀ σ u R

def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundSpacesAgreeAtCommonPoint : Prop := ∀ (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) i T N s₀ V₀ H₀ a₀ b₀ c₀ s₁ V₁ H₁ a₁ b₁ c₁ M e, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i T N →
  _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsRadiusFunction A s₀ V₀ H₀ a₀ b₀ c₀ M e → _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsRadiusFunction A s₁ V₁ H₁ a₁ b₁ c₁ M e → ∀ y ∈ V₀ ∩ V₁,
  IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space b₀) y → IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space c₀) y → IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space b₁) y → IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space c₁) y →
  (∀ w ∈ A.F.tube {y}, A.idealNorm a₀ w * A.idealNorm b₁ w = A.idealNorm a₁ w * A.idealNorm b₀ w) →
  ∀ z ∈ _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.roundSpace A B i T s₀ V₀ a₀ b₀ c₀ M, Desingularization.LogRegularModels.Dominates z (y.map i) → z ∈ _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.roundSpace A B i T s₁ V₁ a₁ b₁ c₁ M

def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsGammaRadius : Prop := ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (s I p : Desingularization.LogRegularModels.IdealSheaf k A.K) (ν : ℕ), A.IsStable s → A.IsStable I → A.IsStable p → 1 ≤ ν →
  ∃ (a b c E : Desingularization.LogRegularModels.IdealSheaf k A.K) (d : ℕ), A.IsStable E ∧ ∀ s', A.IsStable s' → IsLogRefinement A.F s s' →
    (∀ w ∈ A.F.tube A.space, A.ModelBoundsTaylorNorm s E w → IsPrincipalAtCenterOnBlowup A.F s' E w) → ∃ V, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsRadiusFunction A s' V (mulIdeal I (powIdeal s d)) a b c ν.factorial ν ∧
      (∀ y ∈ V, IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space p) y ∧ IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space b) y ∧ IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space c) y ∧ IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space s) y) ∧
      (∀ w ∈ A.F.tube A.space, A.ModelBoundsTaylorNorm s p w → maxDerivNorm A.F s I ν w = ballSup A.F s I 1 w → w ∈ A.F.tube V) ∧
      ∀ w ∈ A.F.tube V, 0 < _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.gammaRadius A s' I ν w ∧ _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.gammaRadius A s' I ν w ^ ν.factorial * A.idealNorm b w = A.idealNorm a w ∧
        (A.ModelBoundsTaylorNorm s' I w → _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.gammaRadius A s' I ν w = 1) ∧
        ∃ n < ν, maxDerivNorm A.F s' (mulIdeal I (powIdeal s d)) n w * _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.gammaRadius A s' I ν w ^ n = A.idealNorm c w * _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.gammaRadius A s' I ν w ^ ν

def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsLambdaRadius : Prop := ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (s W g₁ g₂ : Desingularization.LogRegularModels.IdealSheaf k A.K), A.IsStable s → A.IsStable W → A.IsStable g₁ → A.IsStable g₂ →
  (∀ w ∈ A.F.tube A.space, IsLogRegularAtCenterOnBlowup A.F s w → A.ModelBoundsTaylorNorm s g₁ w ∧ A.ModelBoundsTaylorNorm s g₂ w ∧ A.idealNorm g₁ w ≤ A.idealNorm g₂ w) →
  ∃ (a b c : Desingularization.LogRegularModels.IdealSheaf k A.K) (M d₁ d₂ d₃ d₄ : ℕ), A.IsStable a ∧ A.IsStable b ∧ A.IsStable c ∧ 0 < M ∧
    (∀ w ∈ A.F.tube A.space, IsLogRegularAtCenterOnBlowup A.F s w →
      A.idealNorm c w = ballSup A.F s W (A.idealNorm g₁ w / A.idealNorm g₂ w) w * (A.idealNorm s w ^ d₁ * A.idealNorm g₂ w ^ d₂) ∧
      A.idealNorm a w = ballSup A.F s W (A.idealNorm g₁ w / A.idealNorm g₂ w) w ^ M * (A.idealNorm s w ^ d₃ * A.idealNorm g₂ w ^ d₄) ∧
      ∀ Λ : ℝ, 0 ≤ Λ → Λ ^ M * A.idealNorm b w = A.idealNorm a w → ∀ r, 0 ≤ r → r ≤ 1 →
        (ballSup A.F s W r w ≤ ballSup A.F s W (A.idealNorm g₁ w / A.idealNorm g₂ w) w ↔ r ≤ Λ)) ∧
    ∀ s', A.IsStable s' → IsLogRefinement A.F s s' →
      (∀ w ∈ A.F.tube A.space, A.ModelBoundsTaylorNorm s (mulIdeal (mulIdeal a (mulIdeal b c)) g₂) w → IsPrincipalAtCenterOnBlowup A.F s' (mulIdeal (mulIdeal a (mulIdeal b c)) g₂) w) →
      _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsRadiusFunction A s' {R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s' | ∃ y ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s, Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal y ∧ Desingularization.LogRegularModels.Dominates R y}
        (mulIdeal W (mulIdeal (powIdeal s d₁) (powIdeal g₂ d₂))) a b c M 0

def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction : Prop := ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (m ν : ℕ), A.CodimLE (m + 1) → A.ExistsIdealSeeingOfLowerCodim (m + 1) →
  (∀ B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k, B.effectiveDim = A.effectiveDim → B.CodimLE (m + 1) → B.PointwiseOrderReduction ν) → A.PointwiseOrderReduction (ν + 1)

def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsCubeSystem : Prop := ∀ A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k, ∃ Y : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeSystem k, Y.A ∅ = A

def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsOneVariableCube : Prop := ∀ (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (N : ℕ), 0 < N → ∃ (B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (T : B.K), _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i T N
end Desingularization.SemistableReduction.Cubes
