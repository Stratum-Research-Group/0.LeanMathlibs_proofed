import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.PatchingAndBoundingIdeals
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralClosureIdealDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]
section
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ} (F : EquivariantVarietyWithBoundary vk K j)
def IsCenterOnModel (s : IdealSheaf vk K) (w : GlobalPrincipalization.SeminormPoint vk K) (R : Subalgebra vk.integer K) : Prop := R ∈ normalizedBlowup F.X s ∧ w.HasCenter R
def HasLogCoordinatesAtCenter (s : IdealSheaf vk K) (w : GlobalPrincipalization.SeminormPoint vk K) : Prop := ∃ R, IsCenterOnModel F s w R ∧ HasLogCoordinates (pullback F.X F.π) R
noncomputable def maxTaylorCoeffNorm (s J : IdealSheaf vk K) (n : ℕ) (w : GlobalPrincipalization.SeminormPoint vk K) : ℝ :=
  sSup {t | ∃ R, IsCenterOnModel F s w R ∧ HasLogTaylorExpansion (pullback F.X F.π) R fun _ τ =>
    ∃ f ∈ pullback F.X J R, ∃ d, Finsupp.degree d ≤ n ∧ t = w.v (coeff d (τ f))}
noncomputable def supNormOnBall (s J : IdealSheaf vk K) (r : ℝ) (w : GlobalPrincipalization.SeminormPoint vk K) : ℝ :=
  sSup {t | ∃ R, IsCenterOnModel F s w R ∧ HasLogTaylorExpansion (pullback F.X F.π) R fun _ τ =>
    ∃ f ∈ pullback F.X J R, ∃ d, t = w.v (coeff d (τ f)) * r ^ Finsupp.degree d}
def IsPrincipalAtCenter (s J : IdealSheaf vk K) (w : GlobalPrincipalization.SeminormPoint vk K) : Prop := ∃ R, IsCenterOnModel F s w R ∧ IsPrincipalAt (pullback F.X J) R
def IsPointOfLogBlowup (π : IdealSheaf vk K) (R S : Subalgebra vk.integer K) : Prop :=
  Dominates S R ∧ ∃ E : Set K, E.Finite ∧ (∀ e ∈ E, ∃ a ∈ monomials π R, ∃ b ∈ monomials π R, e = a / b) ∧
    S ∈ spec (GlobalPrincipalization.normalization (Algebra.adjoin vk.integer ((R : Set K) ∪ E)))
def IsLogRefinement (s s' : IdealSheaf vk K) : Prop := ∀ w ∈ F.tube F.X, ∀ R S, IsCenterOnModel F s w R → IsCenterOnModel F s' w S →
  Dominates S R ∧ (HasLogCoordinates (pullback F.X F.π) R → IsPointOfLogBlowup (pullback F.X F.π) R S)
end
section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
def weightIdeal (i : K →ₐ[k] K') (μ : K') (l : ℕ) : IdealSheaf vk K' := fun R => span R {f | f ∈ R ∧ ∃ g, f = i g * μ ^ l}
def torificIdeal (i : K →ₐ[k] K') (μ : K') (M : ℕ) : IdealSheaf vk K' := fun R => span R
  {f | ∃ a : Fin M → K', (∀ l : Fin M, a l ∈ weightIdeal i μ (l : Fin M).1 R) ∧ f = ∏ l, a l}
def IsPrincipalWithUnitRatio (i : K →ₐ[k] K') (X : ModelSpace vk K) (μ : K') (M : ℕ) (a b : IdealSheaf vk K) (R' : Subalgebra vk.integer K') : Prop :=
  ∃ f g : K', pullbackIdeal i X a R' = span R' {f} ∧ pullbackIdeal i X b R' = span R' {g} ∧ IsUnitIn R' (μ ^ M * g / f)
def levelIdeal (i : K →ₐ[k] K') (X : ModelSpace vk K) (μ : K') (M : ℕ) (a b : IdealSheaf vk K) : IdealSheaf vk K' :=
  idealAdd (idealMul (principalIdeal (μ ^ M)) (pullbackIdeal i X b)) (pullbackIdeal i X a)
end
abbrev IsCubeInOneVariable (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (μ : B.K) (N : ℕ) : Prop :=
  IsCube A B i (fun _ : Unit => μ) (fun _ => N)
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
