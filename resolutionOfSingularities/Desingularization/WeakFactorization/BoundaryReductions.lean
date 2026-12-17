import Desingularization.WeakFactorization.BoundaryChamberChain.BoundaryChamberChains
import Desingularization.WeakFactorization.BirationalCobordism.BirationalCobordisms
import Desingularization.WeakFactorization.Gluing.GluingConditions
import Desingularization.WeakFactorization.FactorizationWithBoundary
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization
open Desingularization.SemistableReduction.BallPresentations

universe u

def ChambersWithBoundaryExist (k : Type u) [Field k] : Prop :=
  ∀ [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (K : Type u) [Field K] [Algebra k K]
  (Y : _root_.Desingularization.LogRegularModels.Model k K) (I D₂ : _root_.Desingularization.LogRegularModels.IdealSheaf k K), _root_.Desingularization.LogRegularModels.IsNormalVariety Y → IsRegularSpace Y → _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y I → _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y D₂ → (∀ R ∈ Y, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings D₂ R) → (∀ R ∈ Y, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt D₂ R) →
  IsRegularSpace (_root_.Desingularization.LogRegularModels.normalizedBlowup Y I) → (∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup Y I, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (_root_.Desingularization.LogRegularModels.pullback Y D₂) R) →
  ∃ (L : Type u) (_ : Field L) (_ : Algebra k L) (F : GradedExtension k K L) (m : ℕ) (c : Fin (m + 1) → Chamber F)
    (w : Fin m → Wall F Y (Desingularization.SemistableReduction.BallPresentations.mulIdeal I D₂)), (c 0).space = _root_.Desingularization.LogRegularModels.normalizedBlowup Y I ∧ (c (Fin.last m)).space = Y ∧
    (∀ j, IsModel Y (Desingularization.SemistableReduction.BallPresentations.mulIdeal I D₂) (c j).space) ∧
    (∀ A ∈ (c 0).charts, ∃ t ∈ A, t ≠ 0 ∧ t⁻¹ ∈ A ∧ t ∈ F.homogeneousPart 1) ∧
    (∀ A ∈ (c (Fin.last m)).charts, ∃ t ∈ A, t ≠ 0 ∧ t⁻¹ ∈ A ∧ t ∈ F.homogeneousPart 1) ∧
    (∀ j, ∀ R ∈ (c j).base, (1 : L) ∈ (c j).boundary R → (1 : L) ∈ F.pullbackIdeal Y D₂ R) ∧
    (∀ j : Fin m, ∀ R ∈ (w j).base, (1 : L) ∈ (w j).boundary R → (1 : L) ∈ F.pullbackIdeal Y D₂ R) ∧
    ∀ j : Fin m, (w j).minus = c j.castSucc ∧ (w j).plus = c j.succ

def ZigzagAcrossWallWithBoundary : Prop := ∀ {k K L : Type u} [Field k] [PerfectField k] [Field K] [Algebra k K] [Field L] [Algebra k L]
  (F : GradedExtension k K L) (Y : _root_.Desingularization.LogRegularModels.Model k K) (I D₂ : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (Wd : Wall F Y (Desingularization.SemistableReduction.BallPresentations.mulIdeal I D₂)) (Xm Xp : _root_.Desingularization.LogRegularModels.Model k K) (Dm Dp : _root_.Desingularization.LogRegularModels.IdealSheaf k K),
  _root_.Desingularization.LogRegularModels.IsNormalVariety Y → IsRegularSpace Y → _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y I → _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y D₂ → (∀ R ∈ Y, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings D₂ R) → (∀ R ∈ Y, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt D₂ R) →
  (∀ R ∈ Wd.base, (1 : L) ∈ Wd.boundary R → (1 : L) ∈ F.pullbackIdeal Y D₂ R) →
  IsChamberResolution F Wd.minus Xm Dm → IsChamberResolution F Wd.plus Xp Dp → ZigzagWithBoundary Y (Desingularization.SemistableReduction.BallPresentations.mulIdeal I D₂) D₂ Xm Xp

def SchemesOfSpacesWithBoundary : Prop := WeakFactorizationOfSpacesWithBoundary.{u} → Desingularization.WeakFactorization.WeakFactorizationWithBoundary.{u}

end Desingularization.WeakFactorization
