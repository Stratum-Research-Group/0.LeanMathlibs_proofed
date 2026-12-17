import Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs.MeasureDrop
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs
open Desingularization.SemistableReduction.BallPresentations

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def towerCons {X : _root_.Desingularization.LogRegularModels.Model k K} {π C : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T' : BlowupTower (_root_.Desingularization.LogRegularModels.normalizedBlowup X C) (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)))
    (hC : IsPermissibleCenter X π C) : BlowupTower X π where
  length := T'.length + 1
  spaces := Fin.cons X T'.spaces
  divisors := Fin.cons π T'.divisors
  centers := Fin.cons C T'.centers
  space_zero := rfl
  divisor_zero := rfl
  blowup := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.castSucc_zero, Fin.cons_succ, Fin.cons_zero, Fin.cons_zero]; exact T'.space_zero
    · rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ, Fin.cons_succ]; exact T'.blowup j
  boundary := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.castSucc_zero, Fin.cons_succ, Fin.cons_zero, Fin.cons_zero, Fin.cons_zero]; exact T'.divisor_zero
    · rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ, Fin.cons_succ, Fin.cons_succ]; exact T'.boundary j
  permissible := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_zero, Fin.cons_zero]; exact hC
    · rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ, Fin.cons_succ]; exact T'.permissible j

section
variable {X : _root_.Desingularization.LogRegularModels.Model k K} {π C : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T' : BlowupTower (_root_.Desingularization.LogRegularModels.normalizedBlowup X C) (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)))
  (hC : IsPermissibleCenter X π C)

theorem towerCons_model_zero : (towerCons T' hC).spaces (Fin.castSucc (0 : Fin (T'.length + 1))) = X := by
  simp only [towerCons, Fin.castSucc_zero, Fin.cons_zero]

theorem towerCons_boundary_zero : (towerCons T' hC).divisors (Fin.castSucc (0 : Fin (T'.length + 1))) = π := by
  simp only [towerCons, Fin.castSucc_zero, Fin.cons_zero]

theorem towerCons_center_zero : (towerCons T' hC).centers (0 : Fin (T'.length + 1)) = C := by
  simp only [towerCons, Fin.cons_zero]

theorem towerCons_model_succ (j : Fin T'.length) : (towerCons T' hC).spaces (Fin.castSucc j.succ) = T'.spaces j.castSucc := by
  simp only [towerCons, ← Fin.succ_castSucc, Fin.cons_succ]

theorem towerCons_boundary_succ (j : Fin T'.length) : (towerCons T' hC).divisors (Fin.castSucc j.succ) = T'.divisors j.castSucc := by
  simp only [towerCons, ← Fin.succ_castSucc, Fin.cons_succ]

theorem towerCons_center_succ (j : Fin T'.length) : (towerCons T' hC).centers j.succ = T'.centers j := by
  simp only [towerCons, Fin.cons_succ]

theorem towerCons_last : (towerCons T' hC).last = T'.last ∧ (towerCons T' hC).lastDivisor = T'.lastDivisor := by
  constructor
  · simp only [BlowupTower.last, towerCons, ← Fin.succ_last, Fin.cons_succ]
  · simp only [BlowupTower.lastDivisor, towerCons, ← Fin.succ_last, Fin.cons_succ]

theorem towerCons_alpha (h0 : ∀ R ∈ X, (1 : K) ∉ C R → BoundaryCenter π C R) (hT : T'.ConditionAlpha) :
    (towerCons T' hC).ConditionAlpha := by
  unfold BlowupTower.ConditionAlpha at hT ⊢
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · intro R hR h1
    simp only [towerCons, Fin.castSucc_zero, Fin.cons_zero] at hR h1 ⊢
    exact h0 R hR h1
  · intro R hR h1
    simp only [towerCons, ← Fin.succ_castSucc, Fin.cons_succ] at hR h1 ⊢
    exact hT j R hR h1

theorem towerCons_off (h0 : Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem X π C)
    (hT : ∀ i : Fin T'.length, Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem (T'.spaces i.castSucc) (T'.divisors i.castSucc) (T'.centers i)) :
    ∀ i : Fin (towerCons T' hC).length, Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem ((towerCons T' hC).spaces i.castSucc) ((towerCons T' hC).divisors i.castSucc)
      ((towerCons T' hC).centers i) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [towerCons, Fin.castSucc_zero, Fin.cons_zero]
    exact h0
  · simp only [towerCons, ← Fin.succ_castSucc, Fin.cons_succ]
    exact hT j

end

def towerNil (X : _root_.Desingularization.LogRegularModels.Model k K) (π : _root_.Desingularization.LogRegularModels.IdealSheaf k K) : BlowupTower X π where
  length := 0
  spaces := fun _ => X
  divisors := fun _ => π
  centers := fun i => Fin.elim0 i
  space_zero := rfl
  divisor_zero := rfl
  blowup := fun i => Fin.elim0 i
  boundary := fun i => Fin.elim0 i
  permissible := fun i => Fin.elim0 i

variable [Desingularization.PerfectBaseField k] (F : BirationalAlgebraFacts k)
include F

theorem tower_model_dominates {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hXv : _root_.Desingularization.LogRegularModels.IsNormalVariety X) (T : BlowupTower X π) :
    ∀ m (hm : m < T.length + 1), ∀ S ∈ T.spaces ⟨m, hm⟩, Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra S ∧ ∃ R ∈ X, _root_.Desingularization.LogRegularModels.Dominates S R := by
  intro m
  induction m with
  | zero =>
    intro hm S hS
    have h0 : T.spaces ⟨0, hm⟩ = X := by
      rw [show (⟨0, hm⟩ : Fin (T.length + 1)) = 0 from Fin.ext (by simp)]
      exact T.space_zero
    rw [h0] at hS
    obtain ⟨A, -, hSA, -⟩ := F.normal_variety.1 hXv hS
    exact ⟨(F.subalgebra_spectrum.1.mp hSA).1, S, hS, le_rfl, subset_rfl⟩
  | succ m ih =>
    intro hm S hS
    have hm' : m < T.length := by omega
    have hS' : S ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup
        (T.spaces (Fin.castSucc ⟨m, hm'⟩)) (T.centers ⟨m, hm'⟩) := by
      rw [← T.blowup ⟨m, hm'⟩]
      exact hS
    rw [_root_.Desingularization.LogRegularModels.normalizedBlowup.eq_1] at hS'
    obtain ⟨R, hR, j, -, -, A, -, hSA, hSR⟩ := hS'
    obtain ⟨-, R0, hR0, hRR0⟩ := ih (by omega) R hR
    exact ⟨(F.subalgebra_spectrum.1.mp hSA).1, R0, hR0, le_trans hRR0.1 hSR.1,
      subset_trans hRR0.2 hSR.2⟩

theorem tower_last_dominates {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hXv : _root_.Desingularization.LogRegularModels.IsNormalVariety X) (T : BlowupTower X π) :
    ∀ S ∈ T.last, Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra S ∧ ∃ R ∈ X, _root_.Desingularization.LogRegularModels.Dominates S R := by
  intro S hS
  rw [BlowupTower.last.eq_1] at hS
  exact tower_model_dominates F hXv T T.length (Nat.lt_succ_self _) S hS

end
end Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs
