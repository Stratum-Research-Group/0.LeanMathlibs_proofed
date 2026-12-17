import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.HenselizationRoots.RootValuation
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.HenselizationRoot
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.TameExtensionCompatibility

theorem isRoot_pow {Ω : Type u} [Field Ω] (C : Subfield Ω) : exponent C := by
  classical
  intro r s x' W θ' n x'' hn0 hx b hb
  set E := grothendieckGroup C x' W θ' with hE
  let mono : (Fin r → Fin n) → Ω := fun α => ∏ i, x'' i ^ (α i : ℕ)
  let M : Submodule E Ω :=
    { carrier := {b | ∃ c : (Fin r → Fin n) → E, b = ∑ α, (c α : Ω) * mono α}
      add_mem' := by
        rintro a b ⟨c, rfl⟩ ⟨c', rfl⟩
        exact ⟨c + c', by simp [add_mul, Finset.sum_add_distrib]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro e a ⟨c, rfl⟩
        refine ⟨fun α => e * c α, ?_⟩
        simp [Algebra.smul_def, Finset.mul_sum, mul_assoc] }
  have hmono : ∀ m : Fin r → ℕ, ∏ i, x'' i ^ m i ∈ M := by
    intro m
    set α0 : Fin r → Fin n := fun i => ⟨m i % n, Nat.mod_lt _ hn0⟩ with hα0
    have hq : (∏ i, x' i ^ (m i / n)) ∈ E :=
      prod_mem fun i _ => pow_mem (variable_mem_baseField C x' W θ' i) _
    refine ⟨fun α => if α = α0 then ⟨_, hq⟩ else 0, ?_⟩
    rw [Finset.sum_eq_single α0 (fun β _ hβ => by simp [hβ]) (by simp)]
    dsimp only
    rw [if_pos rfl]
    show _ = (∏ i, x' i ^ (m i / n)) * ∏ i, x'' i ^ ((α0 i : ℕ))
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    show x'' i ^ m i = x' i ^ (m i / n) * x'' i ^ (m i % n)
    rw [← hx i, ← pow_mul, ← pow_add, Nat.div_add_mod]
  have hcl : ∀ y ∈ Submonoid.closure (Set.range x''), y ∈ M := by
    intro y hy
    have : ∃ m : Fin r → ℕ, y = ∏ i, x'' i ^ m i := by
      induction hy using Submonoid.closure_induction with
      | mem y hy =>
        obtain ⟨j, rfl⟩ := hy
        refine ⟨Pi.single j 1, ?_⟩
        rw [Finset.prod_eq_single j (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp)]
        simp
      | one => exact ⟨0, by simp⟩
      | mul y z _ _ hy hz =>
        obtain ⟨m, rfl⟩ := hy
        obtain ⟨m', rfl⟩ := hz
        exact ⟨m + m', by simp [pow_add, Finset.prod_mul_distrib]⟩
    obtain ⟨m, rfl⟩ := this
    exact hmono m
  have halg : ∀ y ∈ Set.range x'', IsAlgebraic E y := by
    rintro _ ⟨i, rfl⟩
    refine ⟨X ^ n - Polynomial.C (⟨x' i, variable_mem_baseField C x' W θ' i⟩ : E), X_pow_sub_C_ne_zero hn0 _, ?_⟩
    simp [hx i]
  have hle : grothendieckGroup C x'' W θ' ≤ (IntermediateField.adjoin E (Set.range x'')).restrictScalars C := by
    refine adjoin_le_iff.2 ?_
    rintro a ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ha)
    · exact (mem_restrictScalars C).2 (subset_adjoin E _ ⟨i, rfl⟩)
    · exact (mem_restrictScalars C).2
        ((IntermediateField.adjoin E (Set.range x'')).algebraMap_mem ⟨W j, generator_mem_baseField C x' W θ' j⟩)
    · rw [Set.mem_singleton_iff] at ha
      rw [ha]
      exact (mem_restrictScalars C).2
        ((IntermediateField.adjoin E (Set.range x'')).algebraMap_mem ⟨θ', root_mem_baseField C x' W θ'⟩)
  have hb1 : b ∈ IntermediateField.adjoin E (Set.range x'') := (mem_restrictScalars C).1 (hle hb)
  have hb2 : b ∈ Algebra.adjoin E (Set.range x'') := by
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halg]
    exact hb1
  have hb3 : b ∈ Subalgebra.toSubmodule (Algebra.adjoin E (Set.range x'')) := hb2
  rw [Algebra.adjoin_eq_span] at hb3
  obtain ⟨c, hc⟩ := (Submodule.span_le.2 (fun y hy => hcl y hy) : _ ≤ M) hb3
  exact ⟨fun α => c α, fun α => (c α).2, hc⟩

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.HenselizationRoot
