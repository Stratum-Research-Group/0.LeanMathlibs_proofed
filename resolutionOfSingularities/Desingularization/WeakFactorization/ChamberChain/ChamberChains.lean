import Desingularization.WeakFactorization.ModelsAndZigzags
import Desingularization.WeakFactorization.RegularSchemesAndFans
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization
open Desingularization.SemistableReduction.BallPresentations

universe u

def WeakFactorizationOfSpaces : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (K : Type u) [Field K] [Algebra k K]
    (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K), _root_.Desingularization.LogRegularModels.IsNormalVariety Y → IsRegularSpace Y → _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y I → IsRegularSpace (_root_.Desingularization.LogRegularModels.normalizedBlowup Y I) → Zigzag Y I (_root_.Desingularization.LogRegularModels.normalizedBlowup Y I) Y

structure ChamberChain {k K : Type u} [Field k] [Field K] [Algebra k K] (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K) where
  length : ℕ
  models : Fin (length + 1) → _root_.Desingularization.LogRegularModels.Model k K
  first : models 0 = _root_.Desingularization.LogRegularModels.normalizedBlowup Y I
  last : models (Fin.last length) = Y
  join : ∀ i : Fin length, Zigzag Y I (models i.castSucc) (models i.succ)

theorem ChamberChain.zigzag_prefix {k K : Type u} [Field k] [Field K] [Algebra k K] {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (c : ChamberChain Y I) : ∀ n (h : n ≤ c.length), Zigzag Y I (c.models 0) (c.models ⟨n, Nat.lt_succ_of_le h⟩) := by
  intro n
  induction n with
  | zero =>
    intro h
    have h0 : (⟨0, Nat.lt_succ_of_le h⟩ : Fin (c.length + 1)) = 0 := Fin.ext (by simp)
    rw [h0]
    exact Relation.ReflTransGen.refl
  | succ m ih =>
    intro h
    have hm : m < c.length := h
    exact Relation.ReflTransGen.trans (ih (Nat.le_of_lt hm)) (c.join ⟨m, hm⟩)

theorem ChamberChain.zigzag {k K : Type u} [Field k] [Field K] [Algebra k K] {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (c : ChamberChain Y I) : Zigzag Y I (_root_.Desingularization.LogRegularModels.normalizedBlowup Y I) Y := by
  have hz := c.zigzag_prefix c.length le_rfl
  have hl : (⟨c.length, Nat.lt_succ_of_le le_rfl⟩ : Fin (c.length + 1)) = Fin.last c.length := rfl
  rw [hl, c.first, c.last] at hz
  exact hz

def ChamberChainsExist : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (K : Type u) [Field K] [Algebra k K]
    (Y : _root_.Desingularization.LogRegularModels.Model k K) (I : _root_.Desingularization.LogRegularModels.IdealSheaf k K), _root_.Desingularization.LogRegularModels.IsNormalVariety Y → IsRegularSpace Y → _root_.Desingularization.LogRegularModels.IsCoherentIdeal Y I → IsRegularSpace (_root_.Desingularization.LogRegularModels.normalizedBlowup Y I) → Nonempty (ChamberChain Y I)

theorem weakFactorizationOfSpaces_of_chamberChains (h : ChamberChainsExist.{u}) : WeakFactorizationOfSpaces.{u} := by
  intro k _ _ p _ _ K _ _ Y I hN hR hC hB
  exact (h k p K Y I hN hR hC hB).some.zigzag

end Desingularization.WeakFactorization
