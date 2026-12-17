import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.FirstHomologyCotangent.Defs
open Algebra MvPolynomial
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.CohomologicalFlatness

variable {A V R : Type u} [CommRing A] [CommRing V] [CommRing R] [Algebra A V] [Algebra A R]

theorem aeval_rename (j : R →ₐ[A] V) (q : MvPolynomial R A) :
    j (aeval (Generators.self A R).val q) = aeval (Generators.self A V).val (rename j q) := by
  rw [MvPolynomial.aeval_rename, ← AlgHom.comp_apply, comp_aeval]
  rfl

theorem mem_ker_iff (j : R →ₐ[A] V) (hj : Function.Injective j) (q : MvPolynomial R A) :
    q ∈ (Generators.self A R).toExtension.ker ↔ rename j q ∈ (Generators.self A V).toExtension.ker := by
  change algebraMap (Generators.self A R).Ring R q = 0 ↔ algebraMap (Generators.self A V).Ring V (rename j q) = 0
  rw [Generators.algebraMap_apply, Generators.algebraMap_apply, ← aeval_rename, map_eq_zero_iff j hj]

theorem sq_le_descent (Φ : MvPolynomial V A) (hΦ : Φ ∈ (Generators.self A V).toExtension.ker ^ 2) :
    ∃ T : Finset V, ∀ (R : Type u) [CommRing R] [Algebra A R] (j : R →ₐ[A] V), Function.Injective j →
      (∀ a ∈ T, a ∈ Set.range j) → ∀ Φ' : MvPolynomial R A, rename j Φ' = Φ →
      Φ' ∈ (Generators.self A R).toExtension.ker ^ 2 := by
  classical
  rw [sq] at hΦ
  refine Submodule.mul_induction_on (C := fun (Ψ : (Generators.self A V).toExtension.Ring) => ∃ T : Finset V,
    ∀ (R : Type u) [CommRing R] [Algebra A R] (j : R →ₐ[A] V), Function.Injective j →
      (∀ a ∈ T, a ∈ Set.range j) → ∀ Φ' : MvPolynomial R A, rename j Φ' = (Ψ : MvPolynomial V A) →
      Φ' ∈ (Generators.self A R).toExtension.ker ^ 2) hΦ ?_ ?_
  · intro a ha b hb
    change MvPolynomial V A at a b
    refine ⟨a.vars ∪ b.vars, fun R _ _ j hj hT Φ' hΦ' => ?_⟩
    obtain ⟨a', rfl⟩ := exists_rename_eq_of_vars_subset_range a j hj (fun x hx => hT x (Finset.mem_union_left _ hx))
    obtain ⟨b', rfl⟩ := exists_rename_eq_of_vars_subset_range b j hj (fun x hx => hT x (Finset.mem_union_right _ hx))
    have : Φ' = a' * b' := rename_injective j hj (by rw [hΦ', map_mul]; rfl)
    rw [this, sq]
    exact Ideal.mul_mem_mul ((mem_ker_iff j hj a').2 ha) ((mem_ker_iff j hj b').2 hb)
  · rintro x y ⟨Tx, hx⟩ ⟨Ty, hy⟩
    change MvPolynomial V A at x y
    refine ⟨Tx ∪ Ty ∪ x.vars, fun R _ _ j hj hT Φ' hΦ' => ?_⟩
    obtain ⟨x', hx'⟩ := exists_rename_eq_of_vars_subset_range x j hj (fun a ha => hT a (Finset.mem_union_right _ ha))
    have h1 := hx R j hj (fun a ha => hT a (Finset.mem_union_left _ (Finset.mem_union_left _ ha))) x' hx'
    have h2 := hy R j hj (fun a ha => hT a (Finset.mem_union_left _ (Finset.mem_union_right _ ha))) (Φ' - x')
      (by rw [map_sub, hΦ', hx']; exact add_sub_cancel_left x y)
    have h3 : Φ' = x' + (Φ' - x') := (add_sub_cancel x' Φ').symm
    rw [h3]
    exact Ideal.add_mem _ h1 h2

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.CohomologicalFlatness
