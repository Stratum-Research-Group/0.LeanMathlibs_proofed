import Desingularization.SemistableReduction.LocalDominatingModels.LocalDominatingModels
import Desingularization.SemistableReduction.LogChartAlgebra.IntegralClosureAndIdealSheaves
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k : Type u} [Field k]
section
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ} (F : Desingularization.LogRegularModels.TorusInvariantPair k K j)
def IsCenterOnNormalizedBlowup (s : Desingularization.LogRegularModels.IdealSheaf k K) (w : Desingularization.LogRegularModels.SeminormPoint k K) (R : Subalgebra k K) : Prop := R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X s ∧ w.HasCenter R
def IsLogRegularAtCenterOnBlowup (s : Desingularization.LogRegularModels.IdealSheaf k K) (w : Desingularization.LogRegularModels.SeminormPoint k K) : Prop := ∃ R, IsCenterOnNormalizedBlowup F s w R ∧ Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) R
noncomputable def maxDerivNorm (s J : Desingularization.LogRegularModels.IdealSheaf k K) (n : ℕ) (w : Desingularization.LogRegularModels.SeminormPoint k K) : ℝ :=
  sSup {t | ∃ R, IsCenterOnNormalizedBlowup F s w R ∧ HasLogTaylorExpansion (Desingularization.LogRegularModels.pullback F.X F.π) R fun _ τ =>
    ∃ f ∈ Desingularization.LogRegularModels.pullback F.X J R, ∃ d, Finsupp.degree d ≤ n ∧ t = w.v (coeff d (τ f))}
noncomputable def ballSup (s J : Desingularization.LogRegularModels.IdealSheaf k K) (r : ℝ) (w : Desingularization.LogRegularModels.SeminormPoint k K) : ℝ :=
  sSup {t | ∃ R, IsCenterOnNormalizedBlowup F s w R ∧ HasLogTaylorExpansion (Desingularization.LogRegularModels.pullback F.X F.π) R fun _ τ =>
    ∃ f ∈ Desingularization.LogRegularModels.pullback F.X J R, ∃ d, t = w.v (coeff d (τ f)) * r ^ Finsupp.degree d}
def IsPrincipalAtCenterOnBlowup (s J : Desingularization.LogRegularModels.IdealSheaf k K) (w : Desingularization.LogRegularModels.SeminormPoint k K) : Prop := ∃ R, IsCenterOnNormalizedBlowup F s w R ∧ IsPrincipalAt (Desingularization.LogRegularModels.pullback F.X J) R
def IsLogBlowupPoint (π : Desingularization.LogRegularModels.IdealSheaf k K) (R S : Subalgebra k K) : Prop :=
  Desingularization.LogRegularModels.Dominates S R ∧ ∃ E : Set K, E.Finite ∧ (∀ e ∈ E, ∃ a ∈ Desingularization.LogRegularModels.monomials π R, ∃ b ∈ Desingularization.LogRegularModels.monomials π R, e = a / b) ∧
    S ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (Algebra.adjoin k ((R : Set K) ∪ E)))
def IsLogRefinement (s s' : Desingularization.LogRegularModels.IdealSheaf k K) : Prop := ∀ w ∈ F.tube F.X, ∀ R S, IsCenterOnNormalizedBlowup F s w R → IsCenterOnNormalizedBlowup F s' w S →
  Desingularization.LogRegularModels.Dominates S R ∧ (Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) R → IsLogBlowupPoint (Desingularization.LogRegularModels.pullback F.X F.π) R S)
end
section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
def weightIdeal (i : K →ₐ[k] K') (μ : K') (l : ℕ) : Desingularization.LogRegularModels.IdealSheaf k K' := fun R => Desingularization.LogRegularModels.spanIn R {f | f ∈ R ∧ ∃ g, f = i g * μ ^ l}
def torificIdeal (i : K →ₐ[k] K') (μ : K') (M : ℕ) : Desingularization.LogRegularModels.IdealSheaf k K' := fun R => Desingularization.LogRegularModels.spanIn R
  {f | ∃ a : Fin M → K', (∀ l : Fin M, a l ∈ weightIdeal i μ (l : Fin M).1 R) ∧ f = ∏ l, a l}
def IsOnWall (i : K →ₐ[k] K') (X : Desingularization.LogRegularModels.Model k K) (μ : K') (M : ℕ) (a b : Desingularization.LogRegularModels.IdealSheaf k K) (R' : Subalgebra k K') : Prop :=
  ∃ f g : K', pullAlong i X a R' = Desingularization.LogRegularModels.spanIn R' {f} ∧ pullAlong i X b R' = Desingularization.LogRegularModels.spanIn R' {g} ∧ Desingularization.LogRegularModels.IsUnitIn R' (μ ^ M * g / f)
def wallIdeal (i : K →ₐ[k] K') (X : Desingularization.LogRegularModels.Model k K) (μ : K') (M : ℕ) (a b : Desingularization.LogRegularModels.IdealSheaf k K) : Desingularization.LogRegularModels.IdealSheaf k K' :=
  addIdeal (mulIdeal (principalIdeal (μ ^ M)) (pullAlong i X b)) (pullAlong i X a)
end
abbrev IsOneVariableCube (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (μ : B.K) (N : ℕ) : Prop :=
  IsCube A B i (fun _ : Unit => μ) (fun _ => N)
end Desingularization.SemistableReduction.Cubes
