import Desingularization.WeakFactorization.ToricTowers.Domination
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ToricTowers
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
  (T1 : MonomialTowers.BlowupTower X π) (T' : MonomialTowers.BlowupTower T1.last T1.lastDivisor)

def towerAppendSpaces (i : Fin (T1.length + T'.length + 1)) : _root_.Desingularization.LogRegularModels.Model k K :=
  if h : i.val ≤ T1.length then T1.spaces ⟨i.val, by omega⟩ else T'.spaces ⟨i.val - T1.length, by omega⟩

def towerAppendDivisors (i : Fin (T1.length + T'.length + 1)) : _root_.Desingularization.LogRegularModels.IdealSheaf k K :=
  if h : i.val ≤ T1.length then T1.divisors ⟨i.val, by omega⟩ else T'.divisors ⟨i.val - T1.length, by omega⟩

def towerAppendCenters (i : Fin (T1.length + T'.length)) : _root_.Desingularization.LogRegularModels.IdealSheaf k K :=
  if h : i.val < T1.length then T1.centers ⟨i.val, h⟩ else T'.centers ⟨i.val - T1.length, by omega⟩

theorem towerAppendSpaces_of_le (i : Fin (T1.length + T'.length + 1)) (h : i.val ≤ T1.length) :
    towerAppendSpaces T1 T' i = T1.spaces ⟨i.val, by omega⟩ := by
  unfold towerAppendSpaces
  exact dif_pos h

theorem towerAppendSpaces_of_ge (i : Fin (T1.length + T'.length + 1)) (h : T1.length ≤ i.val) :
    towerAppendSpaces T1 T' i = T'.spaces ⟨i.val - T1.length, by omega⟩ := by
  unfold towerAppendSpaces
  split_ifs with h'
  · have hi : i.val = T1.length := le_antisymm h' h
    have e : (⟨i.val - T1.length, by omega⟩ : Fin (T'.length + 1)) = 0 := Fin.ext (by simp [hi])
    rw [e, T'.space_zero]
    show T1.spaces ⟨i.val, _⟩ = T1.spaces (Fin.last _)
    congr 1
    exact Fin.ext hi
  · rfl

theorem towerAppendDivisors_of_le (i : Fin (T1.length + T'.length + 1)) (h : i.val ≤ T1.length) :
    towerAppendDivisors T1 T' i = T1.divisors ⟨i.val, by omega⟩ := by
  unfold towerAppendDivisors
  exact dif_pos h

theorem towerAppendDivisors_of_ge (i : Fin (T1.length + T'.length + 1)) (h : T1.length ≤ i.val) :
    towerAppendDivisors T1 T' i = T'.divisors ⟨i.val - T1.length, by omega⟩ := by
  unfold towerAppendDivisors
  split_ifs with h'
  · have hi : i.val = T1.length := le_antisymm h' h
    have e : (⟨i.val - T1.length, by omega⟩ : Fin (T'.length + 1)) = 0 := Fin.ext (by simp [hi])
    rw [e, T'.divisor_zero]
    show T1.divisors ⟨i.val, _⟩ = T1.divisors (Fin.last _)
    congr 1
    exact Fin.ext hi
  · rfl

theorem towerAppendCenters_of_lt (i : Fin (T1.length + T'.length)) (h : i.val < T1.length) : towerAppendCenters T1 T' i = T1.centers ⟨i.val, h⟩ := by
  unfold towerAppendCenters
  exact dif_pos h

theorem towerAppendCenters_of_ge (i : Fin (T1.length + T'.length)) (h : T1.length ≤ i.val) :
    towerAppendCenters T1 T' i = T'.centers ⟨i.val - T1.length, by omega⟩ := by
  unfold towerAppendCenters
  exact dif_neg (by omega)

def towerAppend : MonomialTowers.BlowupTower X π where
  length := T1.length + T'.length
  spaces := towerAppendSpaces T1 T'
  divisors := towerAppendDivisors T1 T'
  centers := towerAppendCenters T1 T'
  space_zero := by rw [towerAppendSpaces_of_le T1 T' 0 (by simp)]; exact T1.space_zero
  divisor_zero := by rw [towerAppendDivisors_of_le T1 T' 0 (by simp)]; exact T1.divisor_zero
  blowup := by
    intro i
    by_cases h : i.val < T1.length
    · rw [towerAppendSpaces_of_le T1 T' i.succ (by simp; omega), towerAppendSpaces_of_le T1 T' i.castSucc (by simp; omega),
        towerAppendCenters_of_lt T1 T' i h]
      exact T1.blowup ⟨i.val, h⟩
    · push_neg at h
      rw [towerAppendSpaces_of_ge T1 T' i.succ (by simp; omega), towerAppendSpaces_of_ge T1 T' i.castSucc (by simp; omega),
        towerAppendCenters_of_ge T1 T' i h]
      have e1 : (⟨i.succ.val - T1.length, by simp; omega⟩ : Fin (T'.length + 1)) =
          (⟨i.val - T1.length, by omega⟩ : Fin T'.length).succ := Fin.ext (by simp; omega)
      rw [e1]
      exact T'.blowup ⟨i.val - T1.length, by omega⟩
  boundary := by
    intro i
    by_cases h : i.val < T1.length
    · rw [towerAppendDivisors_of_le T1 T' i.succ (by simp; omega), towerAppendDivisors_of_le T1 T' i.castSucc (by simp; omega),
        towerAppendSpaces_of_le T1 T' i.castSucc (by simp; omega), towerAppendCenters_of_lt T1 T' i h]
      exact T1.boundary ⟨i.val, h⟩
    · push_neg at h
      rw [towerAppendDivisors_of_ge T1 T' i.succ (by simp; omega), towerAppendDivisors_of_ge T1 T' i.castSucc (by simp; omega),
        towerAppendSpaces_of_ge T1 T' i.castSucc (by simp; omega), towerAppendCenters_of_ge T1 T' i h]
      have e1 : (⟨i.succ.val - T1.length, by simp; omega⟩ : Fin (T'.length + 1)) =
          (⟨i.val - T1.length, by omega⟩ : Fin T'.length).succ := Fin.ext (by simp; omega)
      rw [e1]
      exact T'.boundary ⟨i.val - T1.length, by omega⟩
  permissible := by
    intro i
    by_cases h : i.val < T1.length
    · rw [towerAppendDivisors_of_le T1 T' i.castSucc (by simp; omega), towerAppendSpaces_of_le T1 T' i.castSucc (by simp; omega),
        towerAppendCenters_of_lt T1 T' i h]
      exact T1.permissible ⟨i.val, h⟩
    · push_neg at h
      rw [towerAppendDivisors_of_ge T1 T' i.castSucc (by simp; omega), towerAppendSpaces_of_ge T1 T' i.castSucc (by simp; omega),
        towerAppendCenters_of_ge T1 T' i h]
      exact T'.permissible ⟨i.val - T1.length, by omega⟩

theorem towerAppend_last : (towerAppend T1 T').last = T'.last := by
  show towerAppendSpaces T1 T' (Fin.last _) = T'.spaces (Fin.last _)
  rw [towerAppendSpaces_of_ge T1 T' _ (by simp)]
  congr 1
  ext
  simp

theorem towerAppend_lastDivisor : (towerAppend T1 T').lastDivisor = T'.lastDivisor := by
  show towerAppendDivisors T1 T' (Fin.last _) = T'.divisors (Fin.last _)
  rw [towerAppendDivisors_of_ge T1 T' _ (by simp)]
  congr 1
  ext
  simp

theorem towerAppend_spaces_cases (q : Fin (T1.length + T'.length + 1)) :
    (∃ q1 : Fin (T1.length + 1), (towerAppend T1 T').spaces q = T1.spaces q1 ∧ (towerAppend T1 T').divisors q = T1.divisors q1) ∨
    (∃ q2 : Fin (T'.length + 1), (towerAppend T1 T').spaces q = T'.spaces q2 ∧ (towerAppend T1 T').divisors q = T'.divisors q2) := by
  by_cases h : q.val ≤ T1.length
  · exact Or.inl ⟨⟨q.val, by omega⟩, towerAppendSpaces_of_le T1 T' q h, towerAppendDivisors_of_le T1 T' q h⟩
  · exact Or.inr ⟨⟨q.val - T1.length, by omega⟩, towerAppendSpaces_of_ge T1 T' q (by omega),
      towerAppendDivisors_of_ge T1 T' q (by omega)⟩

end

end Desingularization.WeakFactorization.ToricTowers
