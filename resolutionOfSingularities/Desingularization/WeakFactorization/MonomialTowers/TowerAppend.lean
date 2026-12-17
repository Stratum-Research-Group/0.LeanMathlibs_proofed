import Desingularization.WeakFactorization.MonomialTowers.BlowupTowers
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.MonomialTowers
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def towerAppendModel {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T : BlowupTower X π) (T' : BlowupTower T.last T.lastDivisor) (m : ℕ) : _root_.Desingularization.LogRegularModels.Model k K :=
  if h : m ≤ T.length then T.spaces ⟨m, by omega⟩ else if h' : m - T.length ≤ T'.length then T'.spaces ⟨m - T.length, by omega⟩ else ∅

def towerAppendBoundary {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T : BlowupTower X π) (T' : BlowupTower T.last T.lastDivisor) (m : ℕ) : _root_.Desingularization.LogRegularModels.IdealSheaf k K :=
  if h : m ≤ T.length then T.divisors ⟨m, by omega⟩ else if h' : m - T.length ≤ T'.length then T'.divisors ⟨m - T.length, by omega⟩ else fun _ => ∅

def towerAppendCentre {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T : BlowupTower X π) (T' : BlowupTower T.last T.lastDivisor) (m : ℕ) : _root_.Desingularization.LogRegularModels.IdealSheaf k K :=
  if h : m < T.length then T.centers ⟨m, h⟩ else if h' : m - T.length < T'.length then T'.centers ⟨m - T.length, h'⟩ else fun _ => ∅

theorem fin_apply_congr {α : Sort*} {n : ℕ} (f : Fin n → α) {a b : ℕ} (ha : a < n) (hb : b < n) (h : a = b) :
    f ⟨a, ha⟩ = f ⟨b, hb⟩ := by
  subst h
  rfl

variable {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T : BlowupTower X π) (T' : BlowupTower T.last T.lastDivisor)

theorem towerAppendModel_of_le {m : ℕ} (h : m ≤ T.length) : towerAppendModel T T' m = T.spaces ⟨m, by omega⟩ := by
  unfold towerAppendModel
  rw [dif_pos h]

theorem towerAppendBoundary_of_le {m : ℕ} (h : m ≤ T.length) : towerAppendBoundary T T' m = T.divisors ⟨m, by omega⟩ := by
  unfold towerAppendBoundary
  rw [dif_pos h]

theorem towerAppendCentre_of_lt {m : ℕ} (h : m < T.length) : towerAppendCentre T T' m = T.centers ⟨m, h⟩ := by
  unfold towerAppendCentre
  rw [dif_pos h]

theorem towerAppendModel_add {j : ℕ} (h : j ≤ T'.length) : towerAppendModel T T' (T.length + j) = T'.spaces ⟨j, by omega⟩ := by
  unfold towerAppendModel
  by_cases hj : j = 0
  · subst hj
    rw [dif_pos (by omega)]
    show T.last = T'.spaces 0
    exact T'.space_zero.symm
  · rw [dif_neg (by omega), dif_pos (by omega)]
    exact fin_apply_congr T'.spaces _ _ (by omega)

theorem towerAppendBoundary_add {j : ℕ} (h : j ≤ T'.length) : towerAppendBoundary T T' (T.length + j) = T'.divisors ⟨j, by omega⟩ := by
  unfold towerAppendBoundary
  by_cases hj : j = 0
  · subst hj
    rw [dif_pos (by omega)]
    show T.lastDivisor = T'.divisors 0
    exact T'.divisor_zero.symm
  · rw [dif_neg (by omega), dif_pos (by omega)]
    exact fin_apply_congr T'.divisors _ _ (by omega)

theorem towerAppendCentre_add {j : ℕ} (h : j < T'.length) : towerAppendCentre T T' (T.length + j) = T'.centers ⟨j, h⟩ := by
  unfold towerAppendCentre
  rw [dif_neg (by omega), dif_pos (by omega)]
  exact fin_apply_congr T'.centers _ _ (by omega)

theorem towerAppend_step (m : ℕ) (hm : m < T.length + T'.length) :
    towerAppendModel T T' (m + 1) = _root_.Desingularization.LogRegularModels.normalizedBlowup (towerAppendModel T T' m) (towerAppendCentre T T' m) ∧
    towerAppendBoundary T T' (m + 1) = _root_.Desingularization.LogRegularModels.pullback (towerAppendModel T T' m) (Desingularization.SemistableReduction.BallPresentations.mulIdeal (towerAppendBoundary T T' m) (towerAppendCentre T T' m)) ∧
    IsPermissibleCenter (towerAppendModel T T' m) (towerAppendBoundary T T' m) (towerAppendCentre T T' m) := by
  by_cases hlt : m < T.length
  · rw [towerAppendModel_of_le T T' (show m + 1 ≤ T.length by omega),
      towerAppendModel_of_le T T' (show m ≤ T.length by omega),
      towerAppendBoundary_of_le T T' (show m + 1 ≤ T.length by omega),
      towerAppendBoundary_of_le T T' (show m ≤ T.length by omega),
      towerAppendCentre_of_lt T T' hlt]
    exact ⟨T.blowup ⟨m, hlt⟩, T.boundary ⟨m, hlt⟩, T.permissible ⟨m, hlt⟩⟩
  · obtain ⟨j, rfl⟩ : ∃ j, m = T.length + j := ⟨m - T.length, by omega⟩
    have hj : j < T'.length := by omega
    rw [show T.length + j + 1 = T.length + (j + 1) by omega,
      towerAppendModel_add T T' (show j + 1 ≤ T'.length by omega),
      towerAppendModel_add T T' hj.le,
      towerAppendBoundary_add T T' (show j + 1 ≤ T'.length by omega),
      towerAppendBoundary_add T T' hj.le,
      towerAppendCentre_add T T' hj]
    exact ⟨T'.blowup ⟨j, hj⟩, T'.boundary ⟨j, hj⟩, T'.permissible ⟨j, hj⟩⟩

def BlowupTower.append : BlowupTower X π where
  length := T.length + T'.length
  spaces := fun i => towerAppendModel T T' i
  divisors := fun i => towerAppendBoundary T T' i
  centers := fun i => towerAppendCentre T T' i
  space_zero := by
    show towerAppendModel T T' 0 = X
    rw [towerAppendModel_of_le T T' (Nat.zero_le _)]
    exact (fin_apply_congr T.spaces _ _ (by simp)).trans T.space_zero
  divisor_zero := by
    show towerAppendBoundary T T' 0 = π
    rw [towerAppendBoundary_of_le T T' (Nat.zero_le _)]
    exact (fin_apply_congr T.divisors _ _ (by simp)).trans T.divisor_zero
  blowup := fun i => (towerAppend_step T T' i i.2).1
  boundary := fun i => (towerAppend_step T T' i i.2).2.1
  permissible := fun i => (towerAppend_step T T' i i.2).2.2

theorem BlowupTower.append_last : (T.append T').last = T'.last := by
  show towerAppendModel T T' (T.length + T'.length) = T'.spaces (Fin.last T'.length)
  exact towerAppendModel_add T T' le_rfl

theorem BlowupTower.append_lastBoundary : (T.append T').lastDivisor = T'.lastDivisor := by
  show towerAppendBoundary T T' (T.length + T'.length) = T'.divisors (Fin.last T'.length)
  exact towerAppendBoundary_add T T' le_rfl

theorem BlowupTower.append_steps (i : Fin (T.append T').length) :
    (∃ j : Fin T.length, (T.append T').spaces i.castSucc = T.spaces j.castSucc ∧ (T.append T').divisors i.castSucc = T.divisors j.castSucc ∧
        (T.append T').centers i = T.centers j) ∨
      (∃ j : Fin T'.length, (T.append T').spaces i.castSucc = T'.spaces j.castSucc ∧ (T.append T').divisors i.castSucc = T'.divisors j.castSucc ∧
        (T.append T').centers i = T'.centers j) := by
  obtain ⟨i, hi⟩ := i
  have hl : (T.append T').length = T.length + T'.length := rfl
  by_cases h : i < T.length
  · left
    exact ⟨⟨i, h⟩, towerAppendModel_of_le T T' h.le, towerAppendBoundary_of_le T T' h.le,
      towerAppendCentre_of_lt T T' h⟩
  · right
    obtain ⟨j, rfl⟩ : ∃ j, i = T.length + j := ⟨i - T.length, by omega⟩
    have hj : j < T'.length := by omega
    exact ⟨⟨j, hj⟩, towerAppendModel_add T T' hj.le, towerAppendBoundary_add T T' hj.le,
      towerAppendCentre_add T T' hj⟩

end

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]

theorem BlowupTower.isNormalVariety {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T : BlowupTower X π) (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X) :
    ∀ i, _root_.Desingularization.LogRegularModels.IsNormalVariety (T.spaces i) := by
  intro i
  induction i using Fin.induction with
  | zero => rw [T.space_zero]; exact hX
  | succ i ih =>
    rw [T.blowup i]
    exact (NormalizedBlowupChartDescription.isNormalVariety_normalizedBlowup
      (subalgebraSpectrumProperties k) (ChartProperties.normalVarietyProperties k)
      (ChartProperties.idealSheafAxioms k) (normalizationFinite k)
      (normalizationInvariant k (normalizationFinite k) (ChartProperties.coeffPreservationProperties k))
      (ChartProperties.gradingProperties k) ih (T.permissible i).1.1).1

theorem BlowupTower.liesOver {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T : BlowupTower X π) : ∀ i, Desingularization.SemistableReduction.BirationalAlgebra.LiesOver (T.spaces i) X := by
  intro i
  induction i using Fin.induction with
  | zero =>
    rw [T.space_zero]
    intro R hR
    exact ⟨R, hR, le_rfl, subset_rfl⟩
  | succ i ih =>
    rw [T.blowup i]
    refine NormalizedBlowupProperties.liesOver_trans ?_ ih
    intro R' hR'
    obtain ⟨R, hR, -, -, -, -, -, -, hdom⟩ := hR'
    exact ⟨R, hR, hdom⟩

end

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem exists_blowupTower_append : TowerConcatenation k := by
  intro K _ _ X π T T' hsnc
  refine ⟨T.append T', T.append_last T', T.append_lastBoundary T', T.append_steps T', ?_⟩
  intro II j R hR
  have hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X := hsnc.1
  have hLast : _root_.Desingularization.LogRegularModels.IsNormalVariety T.last := T.isNormalVariety hX _
  have hTop : _root_.Desingularization.LogRegularModels.IsNormalVariety (T'.spaces j) := T'.isNormalVariety hLast j
  have hLoc : IsLocalSubalgebra R := by
    obtain ⟨A, -, hRA, -⟩ := (ChartProperties.normalVarietyProperties k).pt hTop hR
    obtain ⟨p, hp, hRp⟩ := hRA
    rw [hRp]
    exact Localizations.isLocalSubalgebra_localizationAt hp
  exact (ChartProperties.idealSheafAxioms k).pull_pull hX hLast (T.liesOver _) hLoc (T'.liesOver j R hR)

end Desingularization.WeakFactorization.MonomialTowers
