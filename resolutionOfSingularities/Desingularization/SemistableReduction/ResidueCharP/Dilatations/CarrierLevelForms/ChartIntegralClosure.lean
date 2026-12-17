import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ChartAlgebraFiniteness
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.BlowupChartAlgebra
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Submodule
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem pow_mul_le_of_le_span_sup {O : Subalgebra vk.integer K} {φ : K} (hφ : φ ∈ O) {J I N0 T : Submodule O K}
    (hJ : J ≤ Submodule.span O {φ} ⊔ I) (hI1 : I ≤ 1) (hN0I : N0 ≤ I) (hIT : I * I ≤ T) (t : ℕ)
    (hstep : ∀ m ∈ N0, φ ^ t * m ∈ T) : J ^ t * N0 ≤ T := by
  have hsing : ∀ n : ℕ, Submodule.span O {φ ^ n} ≤ 1 := fun n =>
    Submodule.span_le.2 (Set.singleton_subset_iff.2 (mem_one_submodule_of_mem (O.pow_mem hφ n)))
  have hφ1 : Submodule.span O {φ} ≤ 1 :=
    Submodule.span_le.2 (Set.singleton_subset_iff.2 (mem_one_submodule_of_mem hφ))
  have hP : ∀ n : ℕ, J ^ n ≤ Submodule.span O {φ ^ n} ⊔ I := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_zero, Submodule.one_eq_span]; exact le_sup_left
    | succ n ih =>
      rw [pow_succ]
      refine (mul_le_mul' ih hJ).trans ?_
      rw [Submodule.mul_sup, Submodule.sup_mul, Submodule.sup_mul]
      refine sup_le (sup_le ?_ ?_) (sup_le ?_ ?_)
      · rw [Submodule.span_mul_span, Set.singleton_mul_singleton, ← pow_succ]; exact le_sup_left
      · exact le_sup_of_le_right (le_trans (mul_le_mul' (le_refl I) hφ1) (le_of_eq (mul_one I)))
      · exact le_sup_of_le_right (le_trans (mul_le_mul' (hsing n) (le_refl I)) (le_of_eq (one_mul I)))
      · exact le_sup_of_le_right (le_trans (mul_le_mul' (le_refl I) hI1) (le_of_eq (mul_one I)))
  refine (mul_le_mul' (hP t) le_rfl).trans ?_
  rw [Submodule.sup_mul]
  refine sup_le (Submodule.mul_le.2 fun a ha m hm => ?_) ((mul_le_mul' le_rfl hN0I).trans hIT)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
  rw [smul_mul_assoc]; exact T.smul_mem c (hstep m hm)

end Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.BlowupChartAlgebra
