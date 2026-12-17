import Desingularization.SemistableReduction.FunctionFieldModels.DominationByValuationRing
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatedness
import Desingularization.Statements

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.SchemeModels
open Desingularization.SemistableReduction.BallPresentations
universe u

namespace SeparatedModels
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

theorem exists_valuationSubalgebra_dominates_stalkSubalgebra (x : S) :
    ∃ O : Subalgebra k K, (∀ z : K, z ∈ O ∨ z⁻¹ ∈ O) ∧ _root_.Desingularization.LogRegularModels.Dominates O (M.stalkSubalgebra x) := by
  obtain ⟨A, hA, hloc⟩ := IsLocalRing.exists_factor_valuationRing (_root_.Desingularization.SemistableReduction.SchemeModels.SeparatedModels.stalkToField M x)
  let O : Subalgebra k K :=
    { A.toSubring with
      algebraMap_mem' := fun c => by
        obtain ⟨a, ha⟩ := _root_.Desingularization.SemistableReduction.SchemeModels.SeparatedModels.algebraMap_mem_range_stalkToField M x c
        rw [← ha]; exact hA a }
  have hpt : ∀ f ∈ M.stalkSubalgebra x, ∃ a, _root_.Desingularization.SemistableReduction.SchemeModels.SeparatedModels.stalkToField M x a = f := fun f hf => by
    have hf' : f ∈ Set.range (_root_.Desingularization.SemistableReduction.SchemeModels.SeparatedModels.stalkToField M x) := by rw [← _root_.Desingularization.SemistableReduction.SchemeModels.SeparatedModels.coe_stalkSubalgebra_eq_range M x]; exact hf
    exact hf'
  refine ⟨O, A.mem_or_inv_mem, ?_, ?_⟩
  · intro f hf
    obtain ⟨a, rfl⟩ := hpt f hf
    exact hA a
  · rintro f ⟨hf, hn⟩
    obtain ⟨a, rfl⟩ := hpt _ hf
    refine ⟨hA a, fun hu => hn ?_⟩
    obtain ⟨-, h0, hi⟩ := hu
    have hunit : IsUnit ((_root_.Desingularization.SemistableReduction.SchemeModels.SeparatedModels.stalkToField M x).codRestrict A.toSubring hA a) :=
      ⟨⟨_, ⟨_, hi⟩, Subtype.ext (mul_inv_cancel₀ h0), Subtype.ext (inv_mul_cancel₀ h0)⟩, rfl⟩
    obtain ⟨u, hu⟩ := hloc.map_nonunit a hunit
    have hab : a * ↑u⁻¹ = 1 := by rw [← hu]; exact u.mul_inv
    have e : _root_.Desingularization.SemistableReduction.SchemeModels.SeparatedModels.stalkToField M x ↑u⁻¹ = (_root_.Desingularization.SemistableReduction.SchemeModels.SeparatedModels.stalkToField M x a)⁻¹ := by
      apply eq_inv_of_mul_eq_one_right
      rw [← map_mul, hab, map_one]
    refine ⟨hf, h0, ?_⟩
    rw [← e]
    exact Algebra.subset_adjoin ⟨_, rfl⟩

end SeparatedModels

open Desingularization.SemistableReduction.SchemeModels.SeparatedModels in
open Desingularization.SemistableReduction.SchemeModels.SeparatedModels in
theorem stalkSubalgebra_injective {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S]
    (M : FunctionFieldModel S k K) : Function.Injective M.stalkSubalgebra := by
  intro x y h
  obtain ⟨O, hO, hx⟩ := _root_.Desingularization.SemistableReduction.SchemeModels.SeparatedModels.exists_valuationSubalgebra_dominates_stalkSubalgebra M x
  exact _root_.Desingularization.SemistableReduction.SchemeModels.eq_of_dominated_by_valuationRing k K S M x y O hO hx (h ▸ hx)
end Desingularization.SemistableReduction.SchemeModels

