import Foliation.Compat.Regularity.EqOfDominatedByValuationRing
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatedness
import Desingularization.Statements
import Batteries.Tactic.Alias
import Mathlib.RingTheory.Valuation.LocalSubring

set_option autoImplicit false
noncomputable section

end

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Foliation.Compat.Regularity
open Desingularization.LogRegularModels Torification
universe u
section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [AlgebraicGeometry.IsIntegral S] (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S k K)

theorem isLocalRing_stalkSubalgebra (x : S) : IsLocalRing (M.stalkSubalgebra x) := by
  have hmem : ∀ a, Desingularization.SemistableReduction.SchemeModels.SeparatedModels.stalkToField M x a ∈ M.stalkSubalgebra x := fun a => by
    have h : Desingularization.SemistableReduction.SchemeModels.SeparatedModels.stalkToField M x a ∈ (M.stalkSubalgebra x : Set K) := by rw [Desingularization.SemistableReduction.SchemeModels.SeparatedModels.coe_stalkSubalgebra_eq_range]; exact ⟨a, rfl⟩
    exact h
  refine IsLocalRing.of_surjective' ((Desingularization.SemistableReduction.SchemeModels.SeparatedModels.stalkToField M x).codRestrict (M.stalkSubalgebra x) hmem) ?_
  rintro ⟨z, hz⟩
  have h : z ∈ Set.range (Desingularization.SemistableReduction.SchemeModels.SeparatedModels.stalkToField M x) := by rw [← Desingularization.SemistableReduction.SchemeModels.SeparatedModels.coe_stalkSubalgebra_eq_range]; exact hz
  obtain ⟨a, rfl⟩ := h
  exact ⟨a, rfl⟩

theorem exists_valuationSubalgebra_dominates (O : Subalgebra k K) [IsLocalRing O] :
    ∃ V : Subalgebra k K, (∀ z : K, z ∈ V ∨ z⁻¹ ∈ V) ∧ Dominates V O := by
  have : IsLocalRing O.toSubring := ‹IsLocalRing O›
  obtain ⟨B, hB⟩ := (LocalSubring.mk O.toSubring).exists_le_valuationSubring
  obtain ⟨hle, hloc⟩ := LocalSubring.le_def.mp hB
  have hsub : ∀ z ∈ O, z ∈ B := fun z hz => hle hz
  let V : Subalgebra k K :=
    { B.toSubring with algebraMap_mem' := fun c => hsub _ (O.algebraMap_mem c) }
  refine ⟨V, fun z => B.mem_or_inv_mem z, fun z hz => hsub z hz, ?_⟩
  rintro f ⟨hfO, hfu⟩
  refine ⟨hsub f hfO, ?_⟩
  rintro ⟨-, hf0, hfi⟩
  apply hfu
  refine ⟨hfO, hf0, ?_⟩
  have hunit : IsUnit (Subring.inclusion hle ⟨f, hfO⟩) :=
    IsUnit.of_mul_eq_one (⟨f⁻¹, hfi⟩ : B.toSubring) (Subtype.ext (mul_inv_cancel₀ hf0))
  obtain ⟨w, hw⟩ := hloc.map_nonunit _ hunit
  have h1 : f * ((↑w⁻¹ : O.toSubring) : K) = 1 := by
    have h := congrArg Subtype.val w.mul_inv
    rw [hw] at h
    simpa using h
  rw [inv_eq_of_mul_eq_one_right h1]
  exact (↑w⁻¹ : O.toSubring).2

theorem exists_valuationSubalgebra_dominates_stalkSubalgebra (x : S) :
    ∃ O : Subalgebra k K, (∀ z : K, z ∈ O ∨ z⁻¹ ∈ O) ∧ Dominates O (M.stalkSubalgebra x) := by
  have := isLocalRing_stalkSubalgebra M x
  exact exists_valuationSubalgebra_dominates (M.stalkSubalgebra x)
end
open Desingularization.SemistableReduction.SchemeModels.SeparatedModels Regularity in
open Desingularization.SemistableReduction.SchemeModels.SeparatedModels Regularity in
theorem stalkSubalgebra_injective {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [AlgebraicGeometry.IsIntegral S]
    (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S k K) : Function.Injective M.stalkSubalgebra := by
  intro x y hxy
  obtain ⟨O, hO, hx⟩ := exists_valuationSubalgebra_dominates_stalkSubalgebra M x
  have hy : Dominates O (M.stalkSubalgebra y) := hxy ▸ hx
  exact Desingularization.SemistableReduction.SchemeModels.eq_of_dominated_by_valuationRing k K S M x y O hO hx hy
end Foliation.Compat.Regularity
