import Foliation.Curves.Local.Derivations.HenselisationAlgebraic

open Polynomial

universe u

namespace Foliation.Curves.Local.Derivations

section
variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]

abbrev fractionField (S : Subalgebra k Ω) : IntermediateField k Ω := IntermediateField.adjoin k (S : Set Ω)

def adjoinLocalization (S : Subalgebra k Ω) (η : Ω) : Subalgebra k Ω where
  carrier := {x | ∃ P Q : Polynomial S, ‖aeval η Q‖ = 1 ∧ x = aeval η P / aeval η Q}
  mul_mem' := by
    rintro _ _ ⟨P1, Q1, h1, rfl⟩ ⟨P2, Q2, h2, rfl⟩
    refine ⟨P1 * P2, Q1 * Q2, by simp [h1, h2], by simp [div_mul_div_comm]⟩
  add_mem' := by
    rintro _ _ ⟨P1, Q1, h1, rfl⟩ ⟨P2, Q2, h2, rfl⟩
    have h1' : aeval η Q1 ≠ 0 := by intro h; rw [h, norm_zero] at h1; exact zero_ne_one h1
    have h2' : aeval η Q2 ≠ 0 := by intro h; rw [h, norm_zero] at h2; exact zero_ne_one h2
    refine ⟨P1 * Q2 + P2 * Q1, Q1 * Q2, by simp [h1, h2], ?_⟩
    simp only [_root_.map_add, _root_.map_mul]
    field_simp
  algebraMap_mem' c := ⟨C (algebraMap k S c), 1, by simp, by simp⟩

theorem mem_adjoinLocalization {S : Subalgebra k Ω} {η x : Ω} :
    x ∈ adjoinLocalization S η ↔ ∃ P Q : Polynomial S, ‖aeval η Q‖ = 1 ∧ x = aeval η P / aeval η Q := Iff.rfl

theorem aeval_mem_adjoinLocalization (S : Subalgebra k Ω) (η : Ω) (P : Polynomial S) : aeval η P ∈ adjoinLocalization S η :=
  ⟨P, 1, by simp, by simp⟩

theorem subset_adjoinLocalization (S : Subalgebra k Ω) (η : Ω) : (S : Set Ω) ⊆ adjoinLocalization S η := fun s hs => by
  simpa using aeval_mem_adjoinLocalization S η (C ⟨s, hs⟩)

theorem self_mem_adjoinLocalization (S : Subalgebra k Ω) (η : Ω) : η ∈ adjoinLocalization S η := by
  simpa using aeval_mem_adjoinLocalization S η X

def IsHenselRoot (S : Subalgebra k Ω) (η : Ω) : Prop :=
  ‖η‖ < 1 ∧ ∃ G : Polynomial S, G.Monic ∧ aeval η G = 0 ∧ ‖((G.coeff 1 : S) : Ω)‖ = 1

end

end Foliation.Curves.Local.Derivations
