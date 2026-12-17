import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.OrderCalculus
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

def LocalizedFrame.PointwiseRelativeSeeing (A : LocalizedFrame k) : Prop := ∀ (J a b I₀ : IdealSheaf k A.K) (x' x : ℝ), A.IsStable J → A.IsStable a → A.IsStable b → A.IsStable I₀ → x' < x →
  ∃ I, A.IsStable I ∧ ∀ w ∈ A.F.normalizedTube, (A.logIdealNorm a w - A.logIdealNorm b w ≤ x → A.IsDominatedAt I₀ J w ∧ A.IsDominatedAt I₀ a w ∧ A.IsDominatedAt I₀ b w) →
    A.IsDominatedAt I J w ∧ (A.logIdealNorm a w - A.logIdealNorm b w ≤ x' → A.IsEquivalentAt I I₀ w)

def IsOverWall (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (M : ℕ) (a b : IdealSheaf k A.K) (u : B.Point) (w : A.Point) : Prop :=
  u ∈ B.F.tube B.space ∧ w ∈ A.F.tube A.space ∧ IsRestriction i u w ∧ u.v μ ^ M * A.idealNorm b w = A.idealNorm a w

def IsWallSeen (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (M : ℕ) (a b : IdealSheaf k A.K) (Ξ : IdealSheaf k B.K) (u : B.Point) (w : A.Point) :
    Prop := IsOverWall A B i μ M a b u w ∧ B.IsDominatedAt Ξ (pullbackIdeal i A.space a) u ∧ B.IsDominatedAt Ξ (pullbackIdeal i A.space b) u

def IsSlice (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (M : ℕ) (a b : IdealSheaf k A.K) (Ξ : IdealSheaf k B.K) (r : IdealSheaf k A.K) : Prop :=
  A.IsStable r ∧ ∀ u w, IsWallSeen A B i μ M a b Ξ u w → A.IsDominatedAt r a w ∧ A.IsDominatedAt r b w ∧ B.IsDominatedAt (pullbackIdeal i A.space r) Ξ u ∧
    ((u.v μ = 1 ∨ ∃ s, A.IsStable s ∧ Ξ = pullbackIdeal i A.space s ∧ IsLogRegularAtCenter A.F s w) → B.IsDominatedAt Ξ (pullbackIdeal i A.space r) u)

structure IsRadiusFunction (A : LocalizedFrame k) (s : IdealSheaf k A.K) (V : BirationalSpace k A.K) (H a b c : IdealSheaf k A.K) (M e : ℕ) : Prop where
  st : A.IsStable s ∧ A.IsStable H ∧ A.IsStable a ∧ A.IsStable b ∧ A.IsStable c
  pos : 0 < M
  op : IsOpenIn V (normalizedBlowup A.space s)
  inv : A.F.G.IsCoveredByGradedCharts V
  top : ⊤ ∈ V
  good : ∀ y ∈ V, IsLogRegular A.boundaryIdeal y
  num : ∀ w ∈ A.F.tube V, ∀ Λ : ℝ, 0 ≤ Λ → Λ ^ M * A.idealNorm b w = A.idealNorm a w → Λ ≤ 1 ∧
    ballSup A.F s a Λ w ≤ A.idealNorm a w ∧ ballSup A.F s b Λ w ≤ A.idealNorm b w ∧ ballSup A.F s c Λ w ≤ A.idealNorm c w ∧
    ballSup A.F s H Λ w = A.idealNorm c w * Λ ^ e ∧ (∀ r, Λ < r → r ≤ 1 → ballSup A.F s H Λ w < ballSup A.F s H r w) ∧
    (Λ = 1 → IsPrincipalAtCenter A.F s a w ∧ IsPrincipalAtCenter A.F s b w ∧ IsPrincipalAtCenter A.F s c w)

def roundIdeal (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (T : B.K) (s a b c : IdealSheaf k A.K) (M : ℕ) : IdealSheaf k B.K :=
  mulIdeal (pullbackIdeal i A.space s) (mulIdeal (pullbackIdeal i A.space (mulIdeal a (mulIdeal b c))) (wallIdeal i A.space T M a b))

def roundSpace (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (T : B.K) (s : IdealSheaf k A.K) (V : BirationalSpace k A.K) (a b c : IdealSheaf k A.K) (M : ℕ) :
    BirationalSpace k B.K :=
  {z ∈ normalizedBlowup B.space (roundIdeal A B i T s a b c M) | (∃ y ∈ V, Dominates z (y.map i)) ∧ IsOnWall i A.space T M a b z}

structure IsBallRound (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (T : B.K) (N : ℕ) (s : IdealSheaf k A.K) (V : BirationalSpace k A.K)
    (H a b c : IdealSheaf k A.K) (M e : ℕ) (C : TorusVarietyWithBoundary k B.K B.j) (c₀ c₁ : PresentationChain C C.X) : Prop where
  rad : IsRadiusFunction A s V H a b c M e
  X_eq : C.X = roundSpace A B i T s V a b c M
  pp : BoundaryIdealPrincipal C
  set : IsBallLocalization A B i T N s V C c₀ (roundIdeal A B i T s a b c M)
  app : AppendsBallFamily (A := A) i T V c₀ c₁

noncomputable def gammaRadius (A : LocalizedFrame k) (s I : IdealSheaf k A.K) (ν : ℕ) (w : A.Point) : ℝ :=
  sSup {t | ∃ n < ν, t = (maxDerivNorm A.F s I n w / ballSup A.F s I 1 w) ^ ((1:ℝ) / (ν - n : ℕ))}

def LocalizedFrame.PointwiseLogOrderReduction (A : LocalizedFrame k) (ν : ℕ) : Prop := ∀ (n : ℕ) (a b I s₀ : IdealSheaf k A.K) (s : Fin n → IdealSheaf k A.K) (x' x : ℝ),
  A.IsStable a → A.IsStable b → A.IsStable I → A.IsStable s₀ → (∀ l, A.IsStable (s l)) → x' < x →
  let O : IdealSheaf k A.K → A.Point → Prop := fun s w => A.IsDominatedAt s a w ∧ A.IsDominatedAt s b w ∧ maxDerivNorm A.F s I ν w = ballSup A.F s I 1 w;
  let Out : IdealSheaf k A.K → IdealSheaf k A.K → A.Point → Prop := fun s t w =>
    A.IsDominatedAt t I w ∧ A.IsDominatedAt t s w ∧ (A.IsDominatedAt s I w → A.IsDominatedAt s t w);
  ∃ (t₀ : IdealSheaf k A.K) (t : Fin n → IdealSheaf k A.K), A.IsStable t₀ ∧ (∀ l, A.IsStable (t l)) ∧ ∀ w ∈ A.F.normalizedTube, (O s₀ w → Out s₀ t₀ w) ∧
    ∀ l, O (s l) w → (A.logIdealNorm a w - A.logIdealNorm b w ≤ x → A.IsEquivalentAt (s l) s₀ w) →
      Out (s l) (t l) w ∧ (A.logIdealNorm a w - A.logIdealNorm b w ≤ x' → A.IsEquivalentAt (t l) t₀ w)

variable (k)
def PointwiseRelativeSeeingOfUniform : Prop := ∀ (A : LocalizedFrame k) (m : ℕ), A.HasCodimLE m → (∀ B : LocalizedFrame k, B.effectiveDim = A.effectiveDim → B.HasCodimLE m → B.HasRelativeResolution) → A.PointwiseRelativeSeeing

def ExistsSimultaneousSlices : Prop := ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (N M n : ℕ) (a₀ b₀ : IdealSheaf k A.K) (Ξ₀ : IdealSheaf k B.K)
  (a b : Fin n → IdealSheaf k A.K) (Ξ : Fin n → IdealSheaf k B.K), IsCubeOneVariable A B i μ N → 0 < M → A.IsStable a₀ → A.IsStable b₀ → B.IsStable Ξ₀ →
  (∀ l, A.IsStable (a l) ∧ A.IsStable (b l) ∧ B.IsStable (Ξ l)) → ∃ (r₀ : IdealSheaf k A.K) (r : Fin n → IdealSheaf k A.K),
    IsSlice A B i μ M a₀ b₀ Ξ₀ r₀ ∧ ∀ l, IsSlice A B i μ M (a l) (b l) (Ξ l) (r l) ∧ ∀ u w,
      IsWallSeen A B i μ M a₀ b₀ Ξ₀ u w → IsWallSeen A B i μ M (a l) (b l) (Ξ l) u w → B.IsEquivalentAt (Ξ l) Ξ₀ u → A.IsEquivalentAt (r l) r₀ w

def ExistsSliceAtWallPoint : Prop := ∀ (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (N M : ℕ) (a b s₁ s₂ : IdealSheaf k A.K) (Ξ : IdealSheaf k B.K),
  IsCubeOneVariable A B i μ N → 0 < M → A.IsStable a → A.IsStable b → A.IsStable s₁ → A.IsStable s₂ → B.IsStable Ξ → ∃ r, A.IsStable r ∧ ∀ u w,
    IsWallSeen A B i μ M a b Ξ u w → (∀ J, A.IsStable J → B.IsDominatedAt Ξ (pullbackIdeal i A.space J) u → A.IsDominatedAt r J w) ∧
      ∀ s, (s = s₁ ∨ s = s₂) → IsLogRegularAtCenter A.F s w → B.IsEquivalentAt Ξ (pullbackIdeal i A.space s) u → A.IsEquivalentAt r s w

def ExistsRoundCodimDrop : Prop := ∀ (A B : LocalizedFrame k) i T N s V H a b c M e m, IsCubeOneVariable A B i T N → IsRadiusFunction A s V H a b c M e →
  A.HasCodimLE (m + 1) → ∃ (C : TorusVarietyWithBoundary k B.K B.j) (c₀ c₁ : PresentationChain C C.X), IsBallRound A B i T N s V H a b c M e C c₀ c₁ ∧
    ∀ u ∈ C.tube C.X, c₁.HasCodimLE C.X u m

def RoundTubeProperties : Prop := ∀ (A B : LocalizedFrame k) i T N s V H a b c M e C c₀ c₁, IsBallRound A B i T N s V H a b c M e C c₀ c₁ →
  C.G = B.F.G ∧ C.normalizedTube = B.F.normalizedTube ∩ C.tube C.X ∧
  (∀ u, u ∈ C.tube C.X ↔ ∃ w ∈ A.F.tube V, IsOverWall A B i T M a b u w) ∧
  (∀ J', B.IsStable J' → (∀ z ∈ C.X, IsPrincipalAt (pullback B.space J') z) → c₁.IsStableIdeal C.X (pullback B.space J')) ∧
  (∀ J', B.F.IsAdmissibleIdeal B.space J' → ∀ u ∈ C.tube C.X, idealNorm C.X (pullback B.space J') u = B.idealNorm J' u) ∧
  (∀ g, A.F.IsAdmissibleIdeal A.space g → (∀ y ∈ V, IsPrincipalAt (pullback A.space g) y) → ∀ z ∈ C.X, IsPrincipalAt (pullback B.space (pullbackIdeal i A.space g)) z) ∧
  ∀ u ∈ C.tube C.X, ∀ z, (z ∈ C.X ∧ u.HasCenterOn z ↔ IsCenterOnBlowup B.F (roundIdeal A B i T s a b c M) u z) ∧
    (z ∈ C.X ∧ u.HasCenterOn z ↔ IsCenterOnBlowup C (fun R => (R : Set B.K)) u z)

def RoundOnCube : Prop := ∀ (A B : LocalizedFrame k) i T N s V H a b c M e C c₀ c₁, IsBallRound A B i T N s V H a b c M e C c₀ c₁ →
  ∀ σ, c₁.IsStableIdeal C.X σ → ∃ σ', B.IsStable σ' ∧ ∀ u ∈ C.tube C.X, (∀ R, IsCenterOnBlowup C σ u R ↔ IsCenterOnBlowup B.F σ' u R) ∧
    (IsLogRegularAtCenter C σ u ↔ IsLogRegularAtCenter B.F σ' u) ∧ (∀ σ₂, c₀.IsStableIdeal C.X σ₂ → SeeEachOther C σ σ₂ u → ∀ σ₂', B.IsStable σ₂' →
      (∀ R, IsCenterOnBlowup C σ₂ u R ↔ IsCenterOnBlowup B.F σ₂' u R) → B.IsEquivalentAt σ' σ₂' u) ∧
    (IsLogRegularAtCenter C σ u → B.IsDominatedAt σ' (pullbackIdeal i A.space s) u ∧ B.IsDominatedAt σ' (pullbackIdeal i A.space a) u ∧ B.IsDominatedAt σ' (pullbackIdeal i A.space b) u ∧
      (u.v T = 1 → B.IsDominatedAt (pullbackIdeal i A.space s) σ' u) ∧
      ∀ w, IsRestriction i u w → ∀ n < e, maxDerivNorm A.F s H n w * u.v T ^ n = A.idealNorm c w * u.v T ^ e →
        maxDerivNorm B.F σ' (pullbackIdeal i A.space H) (e - 1) u = ballSup B.F σ' (pullbackIdeal i A.space H) 1 u)

def RoundCentersAgreeOnOverlap : Prop := ∀ (A B : LocalizedFrame k) i T N s₀ V₀ C₀ c₀ J₀ (c₀' : PresentationChain C₀ C₀.X) s₁ V₁ C₁ c₁ J₁ (c₁' : PresentationChain C₁ C₁.X),
  IsBallLocalization A B i T N s₀ V₀ C₀ c₀ J₀ → AppendsBallFamily (A := A) i T V₀ c₀ c₀' → IsBallLocalization A B i T N s₁ V₁ C₁ c₁ J₁ →
  AppendsBallFamily (A := A) i T V₁ c₁ c₁' → ⊤ ∈ V₀ → ⊤ ∈ V₁ → ∀ σ, c₀'.IsStableIdeal C₀.X σ → ∃ τ, c₁'.IsStableIdeal C₁.X τ ∧
    ∀ z ∈ C₀.X ∩ C₁.X, (∃ y ∈ V₀ ∩ V₁, Dominates z (y.map i)) → ∀ u ∈ B.F.tube {z}, ∀ R, IsCenterOnBlowup C₁ τ u R ↔ IsCenterOnBlowup C₀ σ u R

def RoundSameCenterOfSameRadius : Prop := ∀ (A B : LocalizedFrame k) i T N s₀ V₀ H₀ a₀ b₀ c₀ s₁ V₁ H₁ a₁ b₁ c₁ M e, IsCubeOneVariable A B i T N →
  IsRadiusFunction A s₀ V₀ H₀ a₀ b₀ c₀ M e → IsRadiusFunction A s₁ V₁ H₁ a₁ b₁ c₁ M e → ∀ y ∈ V₀ ∩ V₁,
  IsPrincipalAt (pullback A.space b₀) y → IsPrincipalAt (pullback A.space c₀) y → IsPrincipalAt (pullback A.space b₁) y → IsPrincipalAt (pullback A.space c₁) y →
  (∀ w ∈ A.F.tube {y}, A.idealNorm a₀ w * A.idealNorm b₁ w = A.idealNorm a₁ w * A.idealNorm b₀ w) →
  ∀ z ∈ roundSpace A B i T s₀ V₀ a₀ b₀ c₀ M, Dominates z (y.map i) → z ∈ roundSpace A B i T s₁ V₁ a₁ b₁ c₁ M

def ExistsGammaRadius : Prop := ∀ (A : LocalizedFrame k) (s I p : IdealSheaf k A.K) (ν : ℕ), A.IsStable s → A.IsStable I → A.IsStable p → 1 ≤ ν →
  ∃ (a b c E : IdealSheaf k A.K) (d : ℕ), A.IsStable E ∧ ∀ s', A.IsStable s' → IsLogRefinement A.F s s' →
    (∀ w ∈ A.F.tube A.space, A.IsDominatedAt s E w → IsPrincipalAtCenter A.F s' E w) → ∃ V, IsRadiusFunction A s' V (mulIdeal I (powIdeal s d)) a b c ν.factorial ν ∧
      (∀ y ∈ V, IsPrincipalAt (pullback A.space p) y ∧ IsPrincipalAt (pullback A.space b) y ∧ IsPrincipalAt (pullback A.space c) y ∧ IsPrincipalAt (pullback A.space s) y) ∧
      (∀ w ∈ A.F.tube A.space, A.IsDominatedAt s p w → maxDerivNorm A.F s I ν w = ballSup A.F s I 1 w → w ∈ A.F.tube V) ∧
      ∀ w ∈ A.F.tube V, 0 < gammaRadius A s' I ν w ∧ gammaRadius A s' I ν w ^ ν.factorial * A.idealNorm b w = A.idealNorm a w ∧
        (A.IsDominatedAt s' I w → gammaRadius A s' I ν w = 1) ∧
        ∃ n < ν, maxDerivNorm A.F s' (mulIdeal I (powIdeal s d)) n w * gammaRadius A s' I ν w ^ n = A.idealNorm c w * gammaRadius A s' I ν w ^ ν

def ExistsLambdaRadius : Prop := ∀ (A : LocalizedFrame k) (s W g₁ g₂ : IdealSheaf k A.K), A.IsStable s → A.IsStable W → A.IsStable g₁ → A.IsStable g₂ →
  (∀ w ∈ A.F.tube A.space, IsLogRegularAtCenter A.F s w → A.IsDominatedAt s g₁ w ∧ A.IsDominatedAt s g₂ w ∧ A.idealNorm g₁ w ≤ A.idealNorm g₂ w) →
  ∃ (a b c : IdealSheaf k A.K) (M d₁ d₂ d₃ d₄ : ℕ), A.IsStable a ∧ A.IsStable b ∧ A.IsStable c ∧ 0 < M ∧
    (∀ w ∈ A.F.tube A.space, IsLogRegularAtCenter A.F s w →
      A.idealNorm c w = ballSup A.F s W (A.idealNorm g₁ w / A.idealNorm g₂ w) w * (A.idealNorm s w ^ d₁ * A.idealNorm g₂ w ^ d₂) ∧
      A.idealNorm a w = ballSup A.F s W (A.idealNorm g₁ w / A.idealNorm g₂ w) w ^ M * (A.idealNorm s w ^ d₃ * A.idealNorm g₂ w ^ d₄) ∧
      ∀ Λ : ℝ, 0 ≤ Λ → Λ ^ M * A.idealNorm b w = A.idealNorm a w → ∀ r, 0 ≤ r → r ≤ 1 →
        (ballSup A.F s W r w ≤ ballSup A.F s W (A.idealNorm g₁ w / A.idealNorm g₂ w) w ↔ r ≤ Λ)) ∧
    ∀ s', A.IsStable s' → IsLogRefinement A.F s s' →
      (∀ w ∈ A.F.tube A.space, A.IsDominatedAt s (mulIdeal (mulIdeal a (mulIdeal b c)) g₂) w → IsPrincipalAtCenter A.F s' (mulIdeal (mulIdeal a (mulIdeal b c)) g₂) w) →
      IsRadiusFunction A s' {R ∈ normalizedBlowup A.space s' | ∃ y ∈ normalizedBlowup A.space s, IsLogRegular A.boundaryIdeal y ∧ Dominates R y}
        (mulIdeal W (mulIdeal (powIdeal s d₁) (powIdeal g₂ d₂))) a b c M 0

def PointwiseLogOrderReductionSucc : Prop := ∀ (A : LocalizedFrame k) (m ν : ℕ), A.HasCodimLE (m + 1) → A.ResolvedInLowerCodim (m + 1) →
  (∀ B : LocalizedFrame k, B.effectiveDim = A.effectiveDim → B.HasCodimLE (m + 1) → B.PointwiseLogOrderReduction ν) → A.PointwiseLogOrderReduction (ν + 1)

def ExistsCubeSystem : Prop := ∀ A : LocalizedFrame k, ∃ Y : CubeSystem k, Y.A ∅ = A

def ExistsCubeOneVariable : Prop := ∀ (A : LocalizedFrame k) (N : ℕ), 0 < N → ∃ (B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (T : B.K), IsCubeOneVariable A B i T N
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
