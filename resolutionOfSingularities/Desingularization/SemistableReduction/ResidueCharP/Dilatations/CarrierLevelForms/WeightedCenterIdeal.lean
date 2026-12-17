import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.LocalGenerators
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.MinorsIdealStability
noncomputable section
open scoped BigOperators Pointwise
namespace Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.LocalIdealGenerators
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

def zeroIdeal : IdealSheaf vk K := fun R => span R ∅

theorem idealAdd_zeroIdeal_left (X : IdealSheaf vk K) (R : Subalgebra vk.integer K) (T : Set K) (hX : X R = span R T) :
    idealAdd zeroIdeal X R = X R := by
  rw [Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ChartGradings.idealAdd_eq_span_union (S₁ := ∅) rfl hX, Set.empty_union, hX]

theorem idealMul_congr_right (I X Y : IdealSheaf vk K) (R : Subalgebra vk.integer K) (h : X R = Y R) :
    idealMul I X R = idealMul I Y R := by
  unfold idealMul
  rw [h]

theorem idealMul_idealAdd_eq_weightedCenterIdeal_zeroIdeal (J I : IdealSheaf vk K) (e : ℕ) (R : Subalgebra vk.integer K) :
    idealMul J (idealAdd (idealMul (idealPow J e) I) (idealPow J (3 * e))) R = weightedCenterIdeal J zeroIdeal I e (2 * e) R := by
  unfold weightedCenterIdeal
  rw [show e + 2 * e = 3 * e by ring]
  exact (idealMul_congr_right _ _ _ R (idealAdd_zeroIdeal_left _ R _ rfl)).symm

theorem isGeneratedOnChart_zeroIdeal (A : Subalgebra vk.integer K) :
    IsGeneratedOnChart A (zeroIdeal (vk := vk)) (fun _ => Set.range (Fin.elim0 : Fin 0 → K)) := by
  refine ⟨fun x hx => ?_, fun R _ => ?_⟩
  · obtain ⟨i, -⟩ := hx
    exact i.elim0
  · show span R ∅ = span R (Set.range (Fin.elim0 : Fin 0 → K))
    rw [Set.range_eq_empty]

theorem eq_span_one_of_one_mem {J : IdealSheaf vk K} {R : Subalgebra vk.integer K} (hJR : J R ⊆ R)
    (hsp : span R (J R) = J R) (h1 : (1 : K) ∈ J R) :
    J R = span R {1} := by
  apply Set.Subset.antisymm
  · intro x hx
    have hx' : x = (⟨x, hJR hx⟩ : R) • (1 : K) := by
      show x = x * 1
      rw [mul_one]
    rw [hx']
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [← hsp]
    exact Submodule.span_mono (Set.singleton_subset_iff.2 h1)
end

end Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.LocalIdealGenerators
