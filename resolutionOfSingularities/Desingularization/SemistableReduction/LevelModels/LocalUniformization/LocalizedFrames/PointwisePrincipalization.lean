import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.LogTaylorCalculus
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

def LocalizedFrame.HasPointwiseRelativeExtension (A : LocalizedFrame vk) : Prop := ∀ (J a b I₀ : IdealSheaf vk A.K) (x' x : ℝ), A.IsStableIdeal J → A.IsStableIdeal a → A.IsStableIdeal b → A.IsStableIdeal I₀ → x' < x →
  ∃ I, A.IsStableIdeal I ∧ ∀ w ∈ A.F.normalizedTube, (A.logNorm a w - A.logNorm b w ≤ x → A.BoundsIdealAt I₀ J w ∧ A.BoundsIdealAt I₀ a w ∧ A.BoundsIdealAt I₀ b w) →
    A.BoundsIdealAt I J w ∧ (A.logNorm a w - A.logNorm b w ≤ x' → A.EquivalentAt I I₀ w)

def LiesOverOnWall (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (μ : B.K) (M : ℕ) (a b : IdealSheaf vk A.K) (u : B.Point) (w : A.Point) : Prop :=
  u ∈ B.F.tube B.variety ∧ w ∈ A.F.tube A.variety ∧ IsRestriction i u w ∧ u.v μ ^ M * A.idealNorm b w = A.idealNorm a w

def WallDetectedByIdeal (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (μ : B.K) (M : ℕ) (a b : IdealSheaf vk A.K) (Ξ : IdealSheaf vk B.K) (u : B.Point) (w : A.Point) :
    Prop := LiesOverOnWall A B i μ M a b u w ∧ B.BoundsIdealAt Ξ (pullbackIdeal i A.variety a) u ∧ B.BoundsIdealAt Ξ (pullbackIdeal i A.variety b) u

def IsSlice (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (μ : B.K) (M : ℕ) (a b : IdealSheaf vk A.K) (Ξ : IdealSheaf vk B.K) (r : IdealSheaf vk A.K) : Prop :=
  A.IsStableIdeal r ∧ ∀ u w, WallDetectedByIdeal A B i μ M a b Ξ u w → A.BoundsIdealAt r a w ∧ A.BoundsIdealAt r b w ∧ B.BoundsIdealAt (pullbackIdeal i A.variety r) Ξ u ∧
    ((u.v μ = 1 ∨ ∃ s, A.IsStableIdeal s ∧ Ξ = pullbackIdeal i A.variety s ∧ HasLogCoordinatesAtCenter A.F s w) → B.BoundsIdealAt Ξ (pullbackIdeal i A.variety r) u)

structure IsRadiusFunction (A : LocalizedFrame vk) (s : IdealSheaf vk A.K) (V : ModelSpace vk A.K) (H a b c : IdealSheaf vk A.K) (M e : ℕ) : Prop where
  st : A.IsStableIdeal s ∧ A.IsStableIdeal H ∧ A.IsStableIdeal a ∧ A.IsStableIdeal b ∧ A.IsStableIdeal c
  pos : 0 < M
  op : IsOpenSubspace V (normalizedBlowup A.variety s)
  inv : A.F.G.IsCoveredByHomogeneousCharts V
  top : ⊤ ∈ V
  good : ∀ y ∈ V, HasLogCoordinates A.boundaryIdeal y
  num : ∀ w ∈ A.F.tube V, ∀ Λ : ℝ, 0 ≤ Λ → Λ ^ M * A.idealNorm b w = A.idealNorm a w → Λ ≤ 1 ∧
    supNormOnBall A.F s a Λ w ≤ A.idealNorm a w ∧ supNormOnBall A.F s b Λ w ≤ A.idealNorm b w ∧ supNormOnBall A.F s c Λ w ≤ A.idealNorm c w ∧
    supNormOnBall A.F s H Λ w = A.idealNorm c w * Λ ^ e ∧ (∀ r, Λ < r → r ≤ 1 → supNormOnBall A.F s H Λ w < supNormOnBall A.F s H r w) ∧
    (Λ = 1 → IsPrincipalAtCenter A.F s a w ∧ IsPrincipalAtCenter A.F s b w ∧ IsPrincipalAtCenter A.F s c w)

def wallBlowupIdeal (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (T : B.K) (s a b c : IdealSheaf vk A.K) (M : ℕ) : IdealSheaf vk B.K :=
  idealMul (pullbackIdeal i A.variety s) (idealMul (pullbackIdeal i A.variety (idealMul a (idealMul b c))) (levelIdeal i A.variety T M a b))

def wallBlowup (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (T : B.K) (s : IdealSheaf vk A.K) (V : ModelSpace vk A.K) (a b c : IdealSheaf vk A.K) (M : ℕ) :
    ModelSpace vk B.K :=
  {z ∈ normalizedBlowup B.variety (wallBlowupIdeal A B i T s a b c M) | (∃ y ∈ V, Dominates z (y.map (i.restrictScalars vk.integer))) ∧ IsPrincipalWithUnitRatio i A.variety T M a b z}

structure IsBallFamilyRound (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (T : B.K) (N : ℕ) (s : IdealSheaf vk A.K) (V : ModelSpace vk A.K)
    (H a b c : IdealSheaf vk A.K) (M e : ℕ) (C : EquivariantVarietyWithBoundary vk B.K B.j) (c₀ c₁ : PresentationChain C C.X) : Prop where
  rad : IsRadiusFunction A s V H a b c M e
  X_eq : C.X = wallBlowup A B i T s V a b c M
  pp : BoundaryIdealIsPrincipal C
  set : IsBallLocalization A B i T N s V C c₀ (wallBlowupIdeal A B i T s a b c M)
  app : AppendsBallFamily (A := A) i T V c₀ c₁

noncomputable def gammaRadius (A : LocalizedFrame vk) (s I : IdealSheaf vk A.K) (ν : ℕ) (w : A.Point) : ℝ :=
  sSup {t | ∃ n < ν, t = (maxTaylorCoeffNorm A.F s I n w / supNormOnBall A.F s I 1 w) ^ ((1:ℝ) / (ν - n : ℕ))}

def LocalizedFrame.HasPointwisePrincipalizationUpToOrder (A : LocalizedFrame vk) (ν : ℕ) : Prop := ∀ (n : ℕ) (a b I s₀ : IdealSheaf vk A.K) (s : Fin n → IdealSheaf vk A.K) (x' x : ℝ),
  A.IsStableIdeal a → A.IsStableIdeal b → A.IsStableIdeal I → A.IsStableIdeal s₀ → (∀ l, A.IsStableIdeal (s l)) → x' < x →
  let O : IdealSheaf vk A.K → A.Point → Prop := fun s w => A.BoundsIdealAt s a w ∧ A.BoundsIdealAt s b w ∧ maxTaylorCoeffNorm A.F s I ν w = supNormOnBall A.F s I 1 w;
  let Out : IdealSheaf vk A.K → IdealSheaf vk A.K → A.Point → Prop := fun s t w =>
    A.BoundsIdealAt t I w ∧ A.BoundsIdealAt t s w ∧ (A.BoundsIdealAt s I w → A.BoundsIdealAt s t w);
  ∃ (t₀ : IdealSheaf vk A.K) (t : Fin n → IdealSheaf vk A.K), A.IsStableIdeal t₀ ∧ (∀ l, A.IsStableIdeal (t l)) ∧ ∀ w ∈ A.F.normalizedTube, (O s₀ w → Out s₀ t₀ w) ∧
    ∀ l, O (s l) w → (A.logNorm a w - A.logNorm b w ≤ x → A.EquivalentAt (s l) s₀ w) →
      Out (s l) (t l) w ∧ (A.logNorm a w - A.logNorm b w ≤ x' → A.EquivalentAt (t l) t₀ w)

variable (vk)
def HasPointwiseRelativeExtensionOfUniform : Prop := ∀ (A : LocalizedFrame vk) (m : ℕ), A.CodimLE m → (∀ B : LocalizedFrame vk, B.degreeZeroTrdeg = A.degreeZeroTrdeg → B.CodimLE m → B.ExtendsEquivalenceOnSector) → A.HasPointwiseRelativeExtension

def ExistsSimultaneousSlices : Prop := ∀ (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (μ : B.K) (N M n : ℕ) (a₀ b₀ : IdealSheaf vk A.K) (Ξ₀ : IdealSheaf vk B.K)
  (a b : Fin n → IdealSheaf vk A.K) (Ξ : Fin n → IdealSheaf vk B.K), IsCubeInOneVariable A B i μ N → 0 < M → A.IsStableIdeal a₀ → A.IsStableIdeal b₀ → B.IsStableIdeal Ξ₀ →
  (∀ l, A.IsStableIdeal (a l) ∧ A.IsStableIdeal (b l) ∧ B.IsStableIdeal (Ξ l)) → ∃ (r₀ : IdealSheaf vk A.K) (r : Fin n → IdealSheaf vk A.K),
    IsSlice A B i μ M a₀ b₀ Ξ₀ r₀ ∧ ∀ l, IsSlice A B i μ M (a l) (b l) (Ξ l) (r l) ∧ ∀ u w,
      WallDetectedByIdeal A B i μ M a₀ b₀ Ξ₀ u w → WallDetectedByIdeal A B i μ M (a l) (b l) (Ξ l) u w → B.EquivalentAt (Ξ l) Ξ₀ u → A.EquivalentAt (r l) r₀ w

def ExistsSliceIdealAtWallPoint : Prop := ∀ (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (μ : B.K) (N M : ℕ) (a b s₁ s₂ : IdealSheaf vk A.K) (Ξ : IdealSheaf vk B.K),
  IsCubeInOneVariable A B i μ N → 0 < M → A.IsStableIdeal a → A.IsStableIdeal b → A.IsStableIdeal s₁ → A.IsStableIdeal s₂ → B.IsStableIdeal Ξ → ∃ r, A.IsStableIdeal r ∧ ∀ u w,
    WallDetectedByIdeal A B i μ M a b Ξ u w → (∀ J, A.IsStableIdeal J → B.BoundsIdealAt Ξ (pullbackIdeal i A.variety J) u → A.BoundsIdealAt r J w) ∧
      ∀ s, (s = s₁ ∨ s = s₂) → HasLogCoordinatesAtCenter A.F s w → B.EquivalentAt Ξ (pullbackIdeal i A.variety s) u → A.EquivalentAt r s w

def ExistsWallBlowupCodimLE : Prop := ∀ (A B : LocalizedFrame vk) i T N s V H a b c M e m, IsCubeInOneVariable A B i T N → IsRadiusFunction A s V H a b c M e →
  A.CodimLE (m + 1) → ∃ (C : EquivariantVarietyWithBoundary vk B.K B.j) (c₀ c₁ : PresentationChain C C.X), IsBallFamilyRound A B i T N s V H a b c M e C c₀ c₁ ∧
    ∀ u ∈ C.tube C.X, c₁.CodimLE C.X u m

def WallBlowupTubeDescription : Prop := ∀ (A B : LocalizedFrame vk) i T N s V H a b c M e C c₀ c₁, IsBallFamilyRound A B i T N s V H a b c M e C c₀ c₁ →
  C.G = B.F.G ∧ C.normalizedTube = B.F.normalizedTube ∩ C.tube C.X ∧
  (∀ u, u ∈ C.tube C.X ↔ ∃ w ∈ A.F.tube V, LiesOverOnWall A B i T M a b u w) ∧
  (∀ J', B.IsStableIdeal J' → (∀ z ∈ C.X, IsPrincipalAt (pullback B.variety J') z) → c₁.IsStableIdeal C.X (pullback B.variety J')) ∧
  (∀ J', B.F.IsAdmissibleIdeal B.variety J' → ∀ u ∈ C.tube C.X, idealNorm C.X (pullback B.variety J') u = B.idealNorm J' u) ∧
  (∀ g, A.F.IsAdmissibleIdeal A.variety g → (∀ y ∈ V, IsPrincipalAt (pullback A.variety g) y) → ∀ z ∈ C.X, IsPrincipalAt (pullback B.variety (pullbackIdeal i A.variety g)) z) ∧
  ∀ u ∈ C.tube C.X, ∀ z, (z ∈ C.X ∧ u.HasCenter z ↔ IsCenterOnModel B.F (wallBlowupIdeal A B i T s a b c M) u z) ∧
    (z ∈ C.X ∧ u.HasCenter z ↔ IsCenterOnModel C (fun R => (R : Set B.K)) u z)

def WallBlowupCompatibleWithCube : Prop := ∀ (A B : LocalizedFrame vk) i T N s V H a b c M e C c₀ c₁, IsBallFamilyRound A B i T N s V H a b c M e C c₀ c₁ →
  ∀ σ, c₁.IsStableIdeal C.X σ → ∃ σ', B.IsStableIdeal σ' ∧ ∀ u ∈ C.tube C.X, (∀ R, IsCenterOnModel C σ u R ↔ IsCenterOnModel B.F σ' u R) ∧
    (HasLogCoordinatesAtCenter C σ u ↔ HasLogCoordinatesAtCenter B.F σ' u) ∧ (∀ σ₂, c₀.IsStableIdeal C.X σ₂ → PointwiseEquivalent C σ σ₂ u → ∀ σ₂', B.IsStableIdeal σ₂' →
      (∀ R, IsCenterOnModel C σ₂ u R ↔ IsCenterOnModel B.F σ₂' u R) → B.EquivalentAt σ' σ₂' u) ∧
    (HasLogCoordinatesAtCenter C σ u → B.BoundsIdealAt σ' (pullbackIdeal i A.variety s) u ∧ B.BoundsIdealAt σ' (pullbackIdeal i A.variety a) u ∧ B.BoundsIdealAt σ' (pullbackIdeal i A.variety b) u ∧
      (u.v T = 1 → B.BoundsIdealAt (pullbackIdeal i A.variety s) σ' u) ∧
      ∀ w, IsRestriction i u w → ∀ n < e, maxTaylorCoeffNorm A.F s H n w * u.v T ^ n = A.idealNorm c w * u.v T ^ e →
        maxTaylorCoeffNorm B.F σ' (pullbackIdeal i A.variety H) (e - 1) u = supNormOnBall B.F σ' (pullbackIdeal i A.variety H) 1 u)

def RoundCompatibleOnOverlap : Prop := ∀ (A B : LocalizedFrame vk) i T N s₀ V₀ C₀ c₀ J₀ (c₀' : PresentationChain C₀ C₀.X) s₁ V₁ C₁ c₁ J₁ (c₁' : PresentationChain C₁ C₁.X),
  IsBallLocalization A B i T N s₀ V₀ C₀ c₀ J₀ → AppendsBallFamily (A := A) i T V₀ c₀ c₀' → IsBallLocalization A B i T N s₁ V₁ C₁ c₁ J₁ →
  AppendsBallFamily (A := A) i T V₁ c₁ c₁' → ⊤ ∈ V₀ → ⊤ ∈ V₁ → ∀ σ, c₀'.IsStableIdeal C₀.X σ → ∃ τ, c₁'.IsStableIdeal C₁.X τ ∧
    ∀ z ∈ C₀.X ∩ C₁.X, (∃ y ∈ V₀ ∩ V₁, Dominates z (y.map (i.restrictScalars vk.integer))) → ∀ u ∈ B.F.tube {z}, ∀ R, IsCenterOnModel C₁ τ u R ↔ IsCenterOnModel C₀ σ u R

def WallBlowupIndependentOfRadius : Prop := ∀ (A B : LocalizedFrame vk) i T N s₀ V₀ H₀ a₀ b₀ c₀ s₁ V₁ H₁ a₁ b₁ c₁ M e, IsCubeInOneVariable A B i T N →
  IsRadiusFunction A s₀ V₀ H₀ a₀ b₀ c₀ M e → IsRadiusFunction A s₁ V₁ H₁ a₁ b₁ c₁ M e → ∀ y ∈ V₀ ∩ V₁,
  IsPrincipalAt (pullback A.variety b₀) y → IsPrincipalAt (pullback A.variety c₀) y → IsPrincipalAt (pullback A.variety b₁) y → IsPrincipalAt (pullback A.variety c₁) y →
  (∀ w ∈ A.F.tube {y}, A.idealNorm a₀ w * A.idealNorm b₁ w = A.idealNorm a₁ w * A.idealNorm b₀ w) →
  ∀ z ∈ wallBlowup A B i T s₀ V₀ a₀ b₀ c₀ M, Dominates z (y.map (i.restrictScalars vk.integer)) → z ∈ wallBlowup A B i T s₁ V₁ a₁ b₁ c₁ M

def ExistsGammaRadius : Prop := ∀ (A : LocalizedFrame vk) (s I p : IdealSheaf vk A.K) (ν : ℕ), A.IsStableIdeal s → A.IsStableIdeal I → A.IsStableIdeal p → 1 ≤ ν →
  ∃ (a b c E : IdealSheaf vk A.K) (d : ℕ), A.IsStableIdeal E ∧ ∀ s', A.IsStableIdeal s' → IsLogRefinement A.F s s' →
    (∀ w ∈ A.F.tube A.variety, A.BoundsIdealAt s E w → IsPrincipalAtCenter A.F s' E w) → ∃ V, IsRadiusFunction A s' V (idealMul I (idealPow s d)) a b c ν.factorial ν ∧
      (∀ y ∈ V, IsPrincipalAt (pullback A.variety p) y ∧ IsPrincipalAt (pullback A.variety b) y ∧ IsPrincipalAt (pullback A.variety c) y ∧ IsPrincipalAt (pullback A.variety s) y) ∧
      (∀ w ∈ A.F.tube A.variety, A.BoundsIdealAt s p w → maxTaylorCoeffNorm A.F s I ν w = supNormOnBall A.F s I 1 w → w ∈ A.F.tube V) ∧
      ∀ w ∈ A.F.tube V, 0 < gammaRadius A s' I ν w ∧ gammaRadius A s' I ν w ^ ν.factorial * A.idealNorm b w = A.idealNorm a w ∧
        (A.BoundsIdealAt s' I w → gammaRadius A s' I ν w = 1) ∧
        ∃ n < ν, maxTaylorCoeffNorm A.F s' (idealMul I (idealPow s d)) n w * gammaRadius A s' I ν w ^ n = A.idealNorm c w * gammaRadius A s' I ν w ^ ν

def ExistsLambdaRadius : Prop := ∀ (A : LocalizedFrame vk) (s W g₁ g₂ : IdealSheaf vk A.K), A.IsStableIdeal s → A.IsStableIdeal W → A.IsStableIdeal g₁ → A.IsStableIdeal g₂ →
  (∀ w ∈ A.F.tube A.variety, HasLogCoordinatesAtCenter A.F s w → A.BoundsIdealAt s g₁ w ∧ A.BoundsIdealAt s g₂ w ∧ A.idealNorm g₁ w ≤ A.idealNorm g₂ w) →
  ∃ (a b c : IdealSheaf vk A.K) (M d₁ d₂ d₃ d₄ : ℕ), A.IsStableIdeal a ∧ A.IsStableIdeal b ∧ A.IsStableIdeal c ∧ 0 < M ∧
    (∀ w ∈ A.F.tube A.variety, HasLogCoordinatesAtCenter A.F s w →
      A.idealNorm c w = supNormOnBall A.F s W (A.idealNorm g₁ w / A.idealNorm g₂ w) w * (A.idealNorm s w ^ d₁ * A.idealNorm g₂ w ^ d₂) ∧
      A.idealNorm a w = supNormOnBall A.F s W (A.idealNorm g₁ w / A.idealNorm g₂ w) w ^ M * (A.idealNorm s w ^ d₃ * A.idealNorm g₂ w ^ d₄) ∧
      ∀ Λ : ℝ, 0 ≤ Λ → Λ ^ M * A.idealNorm b w = A.idealNorm a w → ∀ r, 0 ≤ r → r ≤ 1 →
        (supNormOnBall A.F s W r w ≤ supNormOnBall A.F s W (A.idealNorm g₁ w / A.idealNorm g₂ w) w ↔ r ≤ Λ)) ∧
    ∀ s', A.IsStableIdeal s' → IsLogRefinement A.F s s' →
      (∀ w ∈ A.F.tube A.variety, A.BoundsIdealAt s (idealMul (idealMul a (idealMul b c)) g₂) w → IsPrincipalAtCenter A.F s' (idealMul (idealMul a (idealMul b c)) g₂) w) →
      IsRadiusFunction A s' {R ∈ normalizedBlowup A.variety s' | ∃ y ∈ normalizedBlowup A.variety s, HasLogCoordinates A.boundaryIdeal y ∧ Dominates R y}
        (idealMul W (idealMul (idealPow s d₁) (idealPow g₂ d₂))) a b c M 0

def HasPointwisePrincipalizationSuccOfLower : Prop := ∀ (A : LocalizedFrame vk) (m ν : ℕ), A.CodimLE (m + 1) → A.ExtendsEquivalenceBelowCodim (m + 1) →
  (∀ B : LocalizedFrame vk, B.degreeZeroTrdeg = A.degreeZeroTrdeg → B.CodimLE (m + 1) → B.HasPointwisePrincipalizationUpToOrder ν) → A.HasPointwisePrincipalizationUpToOrder (ν + 1)

def ExistsCubeSystem : Prop := ∀ A : LocalizedFrame vk, ∃ Y : CubeSystem vk, Y.A ∅ = A

def ExistsCubeInOneVariable : Prop := ∀ (A : LocalizedFrame vk) (N : ℕ), 0 < N → ∃ (B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (T : B.K), IsCubeInOneVariable A B i T N

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
