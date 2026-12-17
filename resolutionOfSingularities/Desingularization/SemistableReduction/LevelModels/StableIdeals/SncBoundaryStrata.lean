import Desingularization.SemistableReduction.LevelModels.ChartPresentations.GluedCharts.ClosureAndGluingProperties
open scoped BigOperators
namespace Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SingularLocusIdeals Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame
universe u
variable {k : Type u} [Field k]
structure SncBoundaryOffZeroLocus (A : UniformizerFrame k) (φ : Desingularization.LogRegularModels.IdealSheaf k A.K) {N : ℕ} (E : Fin N → Desingularization.LogRegularModels.IdealSheaf k A.K) : Prop where
  phi : A.IsStableIdeal φ
  st : ∀ l, A.IsStableIdeal (E l)
  loc : ∀ R ∈ A.space, (1 : A.K) ∈ φ R → ∃ (C : Desingularization.LogRegularModels.LogCoordinates R (A.F.π R)) (α : Fin C.r ↪ Fin N), IsSncLogCoord C ∧
    (∀ i, E (α i) R = Desingularization.LogRegularModels.spanIn R {(C.e i : A.K)}) ∧ ∀ l, l ∉ Set.range α → (1 : A.K) ∈ E l R
def SncBoundaryPrincipalSetting (A : UniformizerFrame k) (φ : Desingularization.LogRegularModels.IdealSheaf k A.K) {N : ℕ} (E : Fin N → Desingularization.LogRegularModels.IdealSheaf k A.K) : Prop :=
  SncBoundaryOffZeroLocus A φ E ∧ ∀ R ∈ A.space, IsPrincipalAt φ R ∧ ∀ l, IsPrincipalAt (E l) R
def IsStratumGenericPoint (A : UniformizerFrame k) (φ : Desingularization.LogRegularModels.IdealSheaf k A.K) (ξ : Subalgebra k A.K) (r : ℕ) : Prop :=
  ξ ∈ A.space ∧ (1 : A.K) ∈ φ ξ ∧ ∃ C : Desingularization.LogRegularModels.LogCoordinates ξ (A.F.π ξ), IsSncLogCoord C ∧ C.c = 0 ∧ C.r = r
def ContainsUnitLocus (A : UniformizerFrame k) (φ I : Desingularization.LogRegularModels.IdealSheaf k A.K) : Prop := ∀ R ∈ A.space, (1 : A.K) ∈ φ R → R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space I
end Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc
