import Desingularization.WeakFactorization.ChamberChain.ChamberChains
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization
open Desingularization.SemistableReduction.BallPresentations

universe u

def WeakFactorizationOfSpacesWithBoundary : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (K : Type u) [Field K] [Algebra k K]
    (Y : _root_.Desingularization.LogRegularModels.Model k K) (I D₂ : _root_.Desingularization.LogRegularModels.IdealSheaf k K), _root_.Desingularization.LogRegularModels.IsNormalVariety Y → IsRegularSpace Y → _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y I → _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y D₂ → (∀ R ∈ Y, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings D₂ R) → (∀ R ∈ Y, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt D₂ R) →
    IsRegularSpace (_root_.Desingularization.LogRegularModels.normalizedBlowup Y I) → (∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup Y I, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (_root_.Desingularization.LogRegularModels.pullback Y D₂) R) → ZigzagWithBoundary Y (Desingularization.SemistableReduction.BallPresentations.mulIdeal I D₂) D₂ (_root_.Desingularization.LogRegularModels.normalizedBlowup Y I) Y

structure BoundaryChamberChain {k K : Type u} [Field k] [Field K] [Algebra k K] (Y : _root_.Desingularization.LogRegularModels.Model k K) (I π D₂ : _root_.Desingularization.LogRegularModels.IdealSheaf k K) where
  length : ℕ
  model : Fin (length + 1) → _root_.Desingularization.LogRegularModels.Model k K
  model_zero : model 0 = _root_.Desingularization.LogRegularModels.normalizedBlowup Y I
  model_last : model (Fin.last length) = Y
  zigzag_succ : ∀ i : Fin length, ZigzagWithBoundary Y π D₂ (model i.castSucc) (model i.succ)

theorem BoundaryChamberChain.zigzag_prefix {k K : Type u} [Field k] [Field K] [Algebra k K] {Y : _root_.Desingularization.LogRegularModels.Model k K} {I π D₂ : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (c : BoundaryChamberChain Y I π D₂) : ∀ n (h : n ≤ c.length), ZigzagWithBoundary Y π D₂ (c.model 0) (c.model ⟨n, Nat.lt_succ_of_le h⟩) := by
  intro n
  induction n with
  | zero =>
    intro h
    have e : (⟨0, Nat.lt_succ_of_le h⟩ : Fin (c.length + 1)) = 0 := Fin.ext (by simp)
    rw [e]
    exact Relation.ReflTransGen.refl
  | succ n ih =>
    intro h
    exact Relation.ReflTransGen.trans (ih (Nat.le_of_succ_le h)) (c.zigzag_succ ⟨n, h⟩)

theorem BoundaryChamberChain.zigzag {k K : Type u} [Field k] [Field K] [Algebra k K] {Y : _root_.Desingularization.LogRegularModels.Model k K} {I π D₂ : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (c : BoundaryChamberChain Y I π D₂) : ZigzagWithBoundary Y π D₂ (_root_.Desingularization.LogRegularModels.normalizedBlowup Y I) Y := by
  have h := c.zigzag_prefix c.length le_rfl
  have e : (⟨c.length, Nat.lt_succ_of_le le_rfl⟩ : Fin (c.length + 1)) = Fin.last c.length := rfl
  rw [c.model_zero, e, c.model_last] at h
  exact h

def BoundaryChamberChainsExist : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (K : Type u) [Field K] [Algebra k K]
    (Y : _root_.Desingularization.LogRegularModels.Model k K) (I D₂ : _root_.Desingularization.LogRegularModels.IdealSheaf k K), _root_.Desingularization.LogRegularModels.IsNormalVariety Y → IsRegularSpace Y → _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y I → _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y D₂ → (∀ R ∈ Y, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings D₂ R) → (∀ R ∈ Y, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt D₂ R) →
    IsRegularSpace (_root_.Desingularization.LogRegularModels.normalizedBlowup Y I) → (∀ R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup Y I, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (_root_.Desingularization.LogRegularModels.pullback Y D₂) R) → Nonempty (BoundaryChamberChain Y I (Desingularization.SemistableReduction.BallPresentations.mulIdeal I D₂) D₂)

theorem weak_factorization_of_spaces_with_boundary_of_chains (h : BoundaryChamberChainsExist.{u}) : WeakFactorizationOfSpacesWithBoundary.{u} := by
  intro k _ _ p _ _ K _ _ Y I D₂ hN hR hI hD hnc hp hR' hnc'
  obtain ⟨c⟩ := h k p K Y I D₂ hN hR hI hD hnc hp hR' hnc'
  exact c.zigzag

end Desingularization.WeakFactorization
