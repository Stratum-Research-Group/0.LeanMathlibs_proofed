import Desingularization.WeakFactorization.BoundaryReductions
import Desingularization.WeakFactorization.BirationalCobordism.BirationalCobordisms
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.CobordismIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.BirationalCobordism

universe u

variable (k : Type u) [Field k]

def DegreeOneUnitRefinement : Prop := ∀ {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L] (F : GradedExtension k K L)
  (C : Chamber F), (∀ R ∈ C.base, ∃ t ∈ F.homogeneousPart 1, _root_.Desingularization.LogRegularModels.IsUnitIn R t) →
  ∃ C' : Chamber F, C'.base = C.base ∧ C'.boundary = C.boundary ∧ C'.space = C.space ∧
    ∀ A ∈ C'.charts, ∃ t ∈ A, t ≠ 0 ∧ t⁻¹ ∈ A ∧ t ∈ F.homogeneousPart 1

def ChamberBoundarySwap : Prop := ∀ {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L] (F : GradedExtension k K L)
  (C : Chamber F) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k L), _root_.Desingularization.LogRegularModels.IsCoherentIdeal C.base D → F.grading.IsInvariantIdeal C.base D → (∀ R ∈ C.base, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings D R) →
  (∀ R ∈ C.base, (1 : L) ∈ D R → (1 : L) ∈ C.boundary R) →
  ∃ C' : Chamber F, C'.base = C.base ∧ C'.boundary = D ∧ C'.space = C.space ∧ C'.charts = C.charts

def WallBoundarySwap : Prop := ∀ {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L] (F : GradedExtension k K L)
  (Y : _root_.Desingularization.LogRegularModels.Model k K) (I π : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (w : Wall F Y I) (D : _root_.Desingularization.LogRegularModels.IdealSheaf k L) (Cm Cp : Chamber F),
  Cm.base = w.minus.base → Cm.space = w.minus.space → Cm.charts = w.minus.charts → Cm.boundary = D →
  Cp.base = w.plus.base → Cp.space = w.plus.space → Cp.charts = w.plus.charts → Cp.boundary = D →
  _root_.Desingularization.LogRegularModels.IsCoherentIdeal w.base D → F.grading.IsInvariantIdeal w.base D → (∀ R ∈ w.base, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings D R) →
  (∀ R ∈ w.base, (1 : L) ∈ D R → (1 : L) ∈ w.boundary R) →
  (∀ R ∈ w.base, (1 : L) ∈ F.pullbackIdeal Y π R → (1 : L) ∈ F.pullbackIdeal Y I R ∧ (1 : L) ∈ D R) →
  (∀ R0 ∈ w.space, (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback Y π R0 → (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback Y I R0) →
  (∀ X, IsModel Y I X → IsModel Y π X) →
  ∃ w' : Wall F Y π, w'.minus = Cm ∧ w'.plus = Cp ∧ w'.boundary = D ∧ w'.base = w.base

def UnitOfProductPullback : Prop := ∀ {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L] (F : GradedExtension k K L)
  (Y : _root_.Desingularization.LogRegularModels.Model k K) (I D₂ : _root_.Desingularization.LogRegularModels.IdealSheaf k K), _root_.Desingularization.LogRegularModels.IsNormalVariety Y → _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y I → _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y D₂ → ∀ R : Subalgebra k L,
  (1 : L) ∈ F.pullbackIdeal Y (Desingularization.SemistableReduction.BallPresentations.mulIdeal I D₂) R → (1 : L) ∈ F.pullbackIdeal Y I R ∧ (1 : L) ∈ F.pullbackIdeal Y D₂ R

structure CobordismConditionsWithBoundary {K L : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L] (F : GradedExtension k K L)
    (Y : _root_.Desingularization.LogRegularModels.Model k K) (I D₂ : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (a₀ b₀ : ℕ) (J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (Dβ D : _root_.Desingularization.LogRegularModels.IdealSheaf k L) : Prop where
  cobordism : CobordismConditions k F Y (Desingularization.SemistableReduction.BallPresentations.mulIdeal I D₂) a₀ b₀ J0 Jinf Dβ
  isIdeal_boundary : _root_.Desingularization.LogRegularModels.IsCoherentIdeal (_root_.Desingularization.LogRegularModels.normalizedBlowup (productWithProjectiveLine F.embedding F.gradingElement Y) (gradedIdeal F.embedding F.gradingElement Y J0 Jinf)) D
  invariant_boundary : F.grading.IsInvariantIdeal (_root_.Desingularization.LogRegularModels.normalizedBlowup (productWithProjectiveLine F.embedding F.gradingElement Y) (gradedIdeal F.embedding F.gradingElement Y J0 Jinf)) D
  snc_boundary : ∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (productWithProjectiveLine F.embedding F.gradingElement Y) (gradedIdeal F.embedding F.gradingElement Y J0 Jinf), _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings D R'
  one_mem_boundary_iff : ∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (productWithProjectiveLine F.embedding F.gradingElement Y) (gradedIdeal F.embedding F.gradingElement Y J0 Jinf),
    (1 : L) ∈ D R' ↔ ((1 : L) ∈ Dβ R' ∧ (1 : L) ∈ F.pullbackIdeal Y D₂ R')

def CobordismWithBoundaryExists : Prop := ∀ [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (K L : Type u) [Field K] [Algebra k K]
  [Field L] [Algebra k L] (F : GradedExtension k K L) (Y : _root_.Desingularization.LogRegularModels.Model k K) (I D₂ : _root_.Desingularization.LogRegularModels.IdealSheaf k K),
  _root_.Desingularization.LogRegularModels.IsNormalVariety Y → IsRegularSpace Y → _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y I → _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y D₂ → (∀ R ∈ Y, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings D₂ R) → (∀ R ∈ Y, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt D₂ R) →
  IsRegularSpace (_root_.Desingularization.LogRegularModels.normalizedBlowup Y I) → (∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup Y I, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (_root_.Desingularization.LogRegularModels.pullback Y D₂) R) →
  ∃ (a₀ b₀ : ℕ) (J0 Jinf : ℕ → _root_.Desingularization.LogRegularModels.IdealSheaf k K) (Dβ D : _root_.Desingularization.LogRegularModels.IdealSheaf k L), CobordismConditionsWithBoundary k F Y I D₂ a₀ b₀ J0 Jinf Dβ D

def NormalizedBlowupMulPrincipal : Prop := ∀ {K : Type u} [Field K] [Algebra k K] (Y : _root_.Desingularization.LogRegularModels.Model k K) (I D₂ : _root_.Desingularization.LogRegularModels.IdealSheaf k K),
  _root_.Desingularization.LogRegularModels.IsNormalVariety Y → _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y I → _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y D₂ → (∀ R ∈ Y, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt D₂ R) → _root_.Desingularization.LogRegularModels.normalizedBlowup Y (Desingularization.SemistableReduction.BallPresentations.mulIdeal I D₂) = _root_.Desingularization.LogRegularModels.normalizedBlowup Y I

def ChambersWithBoundaryOfCobordism : Prop := CobordismFieldExists k → CobordismWithBoundaryExists k → LinksBetweenChambers k → DegreeOneUnitRefinement k → ChamberBoundarySwap k →
  WallBoundarySwap k → UnitOfProductPullback k → NormalizedBlowupMulPrincipal k → ChambersWithBoundaryExist k

end Desingularization.WeakFactorization.CobordismIdeals
