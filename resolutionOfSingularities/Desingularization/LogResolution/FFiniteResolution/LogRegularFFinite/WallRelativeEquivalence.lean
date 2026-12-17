import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.NullPresentation
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.RadiusFunction
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

structure IsNullFrameOver {e : ℕ} (s : Fin e → k) (δ : Fin e → Derivation ℤ k k) (D : ℕ) (B : LocalizedFrame k) (M M₀ N₁ : ℕ)
    (C : LocalizedFrame k) (i : B.K →ₐ[k] C.K) (lam : C.K) (F' : TorusVarietyWithBoundary k C.K C.j) (c'' : PresentationChain F' F'.X) : Prop where
  ground : IsPBasisWithDualDerivations B.K s δ D
  jj : ∀ R ∈ B.space, powIdeal B.boundaryIdeal M₀ R ⊆ jacobianIdeal δ D R
  big : M₀ + 2 ≤ M
  pos : 0 < N₁
  cube : IsCubeOneVariable B C i lam N₁
  loc : ∃ (sl : IdealSheaf k C.K) (c' : PresentationChain F' F'.X) (Nf : PresentationFamily F'.X), C.IsStable sl ∧ Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.IsLocalization C.F F' C.c c' sl ∧
    F'.X = {R ∈ normalizedBlowup C.space sl | lam ∈ pullback C.space (pullbackIdeal i B.space (mulIdeal (powIdeal (jacobianIdeal δ D) 2) (powIdeal B.F.π M))) R} ∧
    (∀ R ∈ F'.X, IsPrincipalAt (pullback C.space (pullbackIdeal i B.space (jacobianIdeal δ D))) R) ∧
    c''.tor = c'.tor ∧ c''.M = c'.M ++ [Nf] ∧ ∀ l, IsNullPresentation (Nf.A l) (Nf.p l) lam ∧ (Nf.p l).IsAdaptedToChart (Nf.A l)

def RelativeEquivalenceOfWalls : Prop := ∀ {e : ℕ} (s : Fin e → k) (δ : Fin e → Derivation ℤ k k) (D : ℕ) (B : LocalizedFrame k),
  IsPBasisWithDualDerivations B.K s δ D →
  (∀ (J₀ : IdealSheaf k B.K) (F₀ : TorusVarietyWithBoundary k B.K B.j) (c₀ : PresentationChain F₀ F₀.X) (pp₀ : BoundaryIdealPrincipal F₀), Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.IsLocalization B.F F₀ B.c c₀ J₀ →
    ∀ (M M₀ N₁ : ℕ) (C : LocalizedFrame k) (i : B.K →ₐ[k] C.K) (lam : C.K) (F' : TorusVarietyWithBoundary k C.K C.j) (c'' : PresentationChain F' F'.X)
      (hpp : BoundaryIdealPrincipal F'), IsNullFrameOver k s δ D ⟨B.K, B.j, F₀, c₀, pp₀⟩ M M₀ N₁ C i lam F' c'' →
      ∀ cval : ℝ, Irrational (Real.log cval) → -(N₁ : ℝ) < Real.log cval → Real.log cval < -(2 * M₀ + M : ℝ) →
        ExtendsModelFromRegionOn F' c'' {w ∈ F'.normalizedTube | Real.log (idealNorm F'.X (principalIdeal lam) w) - Real.log (idealNorm F'.X (LocalizedFrame.oneIdeal (⟨C.K, C.j, F', c'', hpp⟩ : LocalizedFrame k)) w) = Real.log cval}) →
  B.HasRelativeResolution

def ExistsPBasisWithDualDerivations : Prop := ∀ (K : Type u) [Field K] [Algebra k K], Algebra.EssFiniteType k K →
  ∃ (e : ℕ) (s : Fin e → k) (δ : Fin e → Derivation ℤ k k) (D : ℕ), IsPBasisWithDualDerivations K s δ D

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes
