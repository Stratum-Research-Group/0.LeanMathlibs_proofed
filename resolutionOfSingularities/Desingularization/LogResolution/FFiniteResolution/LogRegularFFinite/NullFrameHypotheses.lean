import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.WallRelativeEquivalence
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.NullCover
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

def RelativeEquivalenceWithUnitIdeal (A : LocalizedFrame k) : Prop := ∀ (J a b : IdealSheaf k A.K) (x' x : ℝ), A.IsStable J → A.IsStable a → A.IsStable b → 0 < x' → x' < x →
  (∀ w ∈ A.F.normalizedTube, A.idealNorm a w ≤ x * A.idealNorm b w →
    IsEventuallyOnNormalizedTube A.F (fun w' => A.IsDominatedAt A.oneIdeal J w' ∧ A.IsDominatedAt A.oneIdeal a w' ∧ A.IsDominatedAt A.oneIdeal b w') w) →
  ∃ I, A.IsStable I ∧ (∀ w ∈ A.F.normalizedTube, A.IsDominatedAt I J w) ∧
    ∀ w ∈ A.F.normalizedTube, A.idealNorm a w ≤ x' * A.idealNorm b w → IsEventuallyOnNormalizedTube A.F (A.IsEquivalentAt I A.oneIdeal) w

def RelativeEquivalenceOfLocalizations : Prop := ∀ B : LocalizedFrame k, (∀ (J₀ : IdealSheaf k B.K) (F₀ : TorusVarietyWithBoundary k B.K B.j) (c₀ : PresentationChain F₀ F₀.X) (pp₀ : BoundaryIdealPrincipal F₀),
  Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.IsLocalization B.F F₀ B.c c₀ J₀ → RelativeEquivalenceWithUnitIdeal k ⟨B.K, B.j, F₀, c₀, pp₀⟩) → B.HasRelativeResolution

def ExistsNullCubeLocalizationWithTube : Prop := ∀ (e : ℕ) (s : Fin e → k) (δ : Fin e → Derivation ℤ k k) (B : LocalizedFrame k) (D M M₀ N₁ : ℕ),
  IsPBasisWithDualDerivations B.K s δ D → ChainMovesConstantsByRadius B.c → (∀ R ∈ B.space, powIdeal B.boundaryIdeal M₀ R ⊆ jacobianIdeal δ D R) → M₀ + 2 ≤ M → 0 < N₁ →
  ∃ (C : LocalizedFrame k) (i : B.K →ₐ[k] C.K) (lam : C.K) (sl : IdealSheaf k C.K) (F' : TorusVarietyWithBoundary k C.K C.j) (c' : PresentationChain F' F'.X),
    IsCubeOneVariable B C i lam N₁ ∧ C.IsStable sl ∧ Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.IsLocalization C.F F' C.c c' sl ∧ BoundaryIdealPrincipal F' ∧
    F'.X = {R ∈ normalizedBlowup C.space sl | lam ∈ pullback C.space (pullbackIdeal i B.space (mulIdeal (powIdeal (jacobianIdeal δ D) 2) (powIdeal B.F.π M))) R} ∧
    (∀ R ∈ F'.X, IsPrincipalAt (pullback C.space (pullbackIdeal i B.space (jacobianIdeal δ D))) R) ∧ NullCover k δ D M N₁ B C i lam F' ∧
    (∀ u ∈ C.F.tube C.space, u.v lam < idealNorm C.space (pullbackIdeal i B.space (mulIdeal (powIdeal (jacobianIdeal δ D) 2) (powIdeal B.F.π M))) u →
      u ∈ F'.tube F'.X) ∧
    IsLogRefinement C.F (LocalizedFrame.oneIdeal C) sl

def NullFrameHypotheses {e : ℕ} (s : Fin e → k) (δ : Fin e → Derivation ℤ k k) (D : ℕ) (A : LocalizedFrame k) (M M₀ N₁ : ℕ) (C : LocalizedFrame k)
    (i : A.K →ₐ[k] C.K) (lam : C.K) (sl : IdealSheaf k C.K) (F' : TorusVarietyWithBoundary k C.K C.j) (c' c'' : PresentationChain F' F'.X) : Prop :=
  IsNullFrameOver k s δ D A M M₀ N₁ C i lam F' c'' ∧ C.IsStable sl ∧ Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.IsLocalization C.F F' C.c c' sl ∧
    (∀ u ∈ C.F.tube C.space, u.v lam < idealNorm C.space (pullbackIdeal i A.space (mulIdeal (powIdeal (jacobianIdeal δ D) 2) (powIdeal A.F.π M))) u →
      u ∈ F'.tube F'.X) ∧
    IsLogRefinement C.F (LocalizedFrame.oneIdeal C) sl

def UnitIdealDominatesOnNullFrame : Prop := ∀ {e : ℕ} (s : Fin e → k) (δ : Fin e → Derivation ℤ k k) (D : ℕ) (A : LocalizedFrame k) (M M₀ N₁ : ℕ)
  (C : LocalizedFrame k) (i : A.K →ₐ[k] C.K) (lam : C.K) (sl : IdealSheaf k C.K) (F' : TorusVarietyWithBoundary k C.K C.j) (c' c'' : PresentationChain F' F'.X)
  (hpp : BoundaryIdealPrincipal F'), NullFrameHypotheses k s δ D A M M₀ N₁ C i lam sl F' c' c'' → ∀ X : IdealSheaf k A.K, A.IsStable X → ∀ u ∈ F'.normalizedTube, ∀ w, IsRestriction i u w →
    IsEventuallyOnNormalizedTube A.F (A.IsDominatedAt A.oneIdeal X) w →
    IsEventuallyOnNormalizedTube F' (ModelControlsIdealAt F' (LocalizedFrame.oneIdeal (⟨C.K, C.j, F', c'', hpp⟩ : LocalizedFrame k)) (pullback C.space (pullbackIdeal i A.space X))) u

def NearOnWallExtendsToBand : Prop := ∀ {e : ℕ} (s : Fin e → k) (δ : Fin e → Derivation ℤ k k) (D : ℕ) (A : LocalizedFrame k) (M M₀ N₁ : ℕ)
  (C : LocalizedFrame k) (i : A.K →ₐ[k] C.K) (lam : C.K) (sl : IdealSheaf k C.K) (F' : TorusVarietyWithBoundary k C.K C.j) (c' c'' : PresentationChain F' F'.X)
  (hpp : BoundaryIdealPrincipal F'), NullFrameHypotheses k s δ D A M M₀ N₁ C i lam sl F' c' c'' → ∀ cval : ℝ, -(N₁ : ℝ) < Real.log cval →
  Real.log cval < -(2 * M₀ + M : ℝ) →
  ∀ (a b : IdealSheaf k C.K) (x' x : ℝ) (P : SeminormPoint k C.K → Prop), c''.IsStableIdeal F'.X a → c''.IsStableIdeal F'.X b → x' < x →
  (∀ u ∈ {w ∈ F'.normalizedTube | Real.log (idealNorm F'.X (principalIdeal lam) w) -
      Real.log (idealNorm F'.X (LocalizedFrame.oneIdeal (⟨C.K, C.j, F', c'', hpp⟩ : LocalizedFrame k)) w) = Real.log cval},
    idealNorm F'.X a u ≤ x * idealNorm F'.X b u → IsEventuallyOnNormalizedTube F' P u) →
  ∃ ε > 0, ∀ u ∈ C.F.normalizedTube, |Real.log (u.v lam) - Real.log cval| ≤ ε →
    u ∈ F'.normalizedTube ∧ (idealNorm F'.X a u ≤ x' * idealNorm F'.X b u → P u)

def StableIdealExtendsToCube : Prop := ∀ {e : ℕ} (s : Fin e → k) (δ : Fin e → Derivation ℤ k k) (D : ℕ) (A : LocalizedFrame k) (M M₀ N₁ : ℕ)
  (C : LocalizedFrame k) (i : A.K →ₐ[k] C.K) (lam : C.K) (sl : IdealSheaf k C.K) (F' : TorusVarietyWithBoundary k C.K C.j) (c' c'' : PresentationChain F' F'.X)
  (hpp : BoundaryIdealPrincipal F'), NullFrameHypotheses k s δ D A M M₀ N₁ C i lam sl F' c' c'' → ∀ I' : IdealSheaf k C.K, c''.IsStableIdeal F'.X I' → ∃ Ξ : IdealSheaf k C.K, C.IsStable Ξ ∧
    ∀ u ∈ F'.normalizedTube, ∀ w, IsRestriction i u w →
      (∀ X : IdealSheaf k A.K, A.IsStable X → ModelControlsIdealAt F' I' (pullback C.space (pullbackIdeal i A.space X)) u →
        C.IsDominatedAt Ξ (pullbackIdeal i A.space X) u ∧ C.IsDominatedAt Ξ (pullbackIdeal i A.space A.oneIdeal) u ∧ ∀ q : ℕ, C.IsDominatedAt Ξ (pullbackIdeal i A.space (powIdeal A.F.π q)) u) ∧
      (IsLogRegularAtCenter A.F A.oneIdeal w → SeeEachOther F' I' (LocalizedFrame.oneIdeal (⟨C.K, C.j, F', c'', hpp⟩ : LocalizedFrame k)) u → C.IsEquivalentAt Ξ (pullbackIdeal i A.space A.oneIdeal) u)

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes
