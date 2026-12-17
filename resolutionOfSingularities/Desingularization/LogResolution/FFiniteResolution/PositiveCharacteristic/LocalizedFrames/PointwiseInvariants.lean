import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.DimensionInduction
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.IdealSheafAndIntegralClosureProperties
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k]
section
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ} (F : TorusVarietyWithBoundary k K j)
def IsCenterOnBlowup (s : IdealSheaf k K) (w : GlobalPresentations.SeminormPoint k K) (R : Subalgebra k K) : Prop := R ∈ normalizedBlowup F.X s ∧ w.HasCenterOn R
def IsLogRegularAtCenter (s : IdealSheaf k K) (w : GlobalPresentations.SeminormPoint k K) : Prop := ∃ R, IsCenterOnBlowup F s w R ∧ IsLogRegular (pullback F.X F.π) R
noncomputable def maxDerivNorm (s J : IdealSheaf k K) (n : ℕ) (w : GlobalPresentations.SeminormPoint k K) : ℝ :=
  sSup {t | ∃ R, IsCenterOnBlowup F s w R ∧ HasTaylorFamily (pullback F.X F.π) R fun _ τ =>
    ∃ f ∈ pullback F.X J R, ∃ d, Finsupp.degree d ≤ n ∧ t = w.v (coeff d (τ f))}
noncomputable def ballSup (s J : IdealSheaf k K) (r : ℝ) (w : GlobalPresentations.SeminormPoint k K) : ℝ :=
  sSup {t | ∃ R, IsCenterOnBlowup F s w R ∧ HasTaylorFamily (pullback F.X F.π) R fun _ τ =>
    ∃ f ∈ pullback F.X J R, ∃ d, t = w.v (coeff d (τ f)) * r ^ Finsupp.degree d}
def IsPrincipalAtCenter (s J : IdealSheaf k K) (w : GlobalPresentations.SeminormPoint k K) : Prop := ∃ R, IsCenterOnBlowup F s w R ∧ IsPrincipalAt (pullback F.X J) R
def IsLogBlowupPoint (π : IdealSheaf k K) (R S : Subalgebra k K) : Prop :=
  Dominates S R ∧ ∃ E : Set K, E.Finite ∧ (∀ e ∈ E, ∃ a ∈ monomials π R, ∃ b ∈ monomials π R, e = a / b) ∧
    S ∈ spec (GlobalPresentations.normalization (Algebra.adjoin k ((R : Set K) ∪ E)))
def IsLogRefinement (s s' : IdealSheaf k K) : Prop := ∀ w ∈ F.tube F.X, ∀ R S, IsCenterOnBlowup F s w R → IsCenterOnBlowup F s' w S →
  Dominates S R ∧ (IsLogRegular (pullback F.X F.π) R → IsLogBlowupPoint (pullback F.X F.π) R S)
end
section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
def weightIdeal (i : K →ₐ[k] K') (μ : K') (l : ℕ) : IdealSheaf k K' := fun R => spanIn R {f | f ∈ R ∧ ∃ g, f = i g * μ ^ l}
def torificIdeal (i : K →ₐ[k] K') (μ : K') (M : ℕ) : IdealSheaf k K' := fun R => spanIn R
  {f | ∃ a : Fin M → K', (∀ l : Fin M, a l ∈ weightIdeal i μ (l : Fin M).1 R) ∧ f = ∏ l, a l}
def IsOnWall (i : K →ₐ[k] K') (X : BirationalSpace k K) (μ : K') (M : ℕ) (a b : IdealSheaf k K) (R' : Subalgebra k K') : Prop :=
  ∃ f g : K', pullbackIdeal i X a R' = spanIn R' {f} ∧ pullbackIdeal i X b R' = spanIn R' {g} ∧ IsUnitIn R' (μ ^ M * g / f)
def wallIdeal (i : K →ₐ[k] K') (X : BirationalSpace k K) (μ : K') (M : ℕ) (a b : IdealSheaf k K) : IdealSheaf k K' :=
  addIdeal (mulIdeal (principalIdeal (μ ^ M)) (pullbackIdeal i X b)) (pullbackIdeal i X a)
end
abbrev IsCubeOneVariable (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (N : ℕ) : Prop :=
  IsCube A B i (fun _ : Unit => μ) (fun _ => N)
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
