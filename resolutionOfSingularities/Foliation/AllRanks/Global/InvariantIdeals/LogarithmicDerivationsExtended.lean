import Foliation.AllRanks.Global.InvariantIdeals.DerivationExtensionToClosure

universe u

set_option synthInstance.maxHeartbeats 400000

namespace Foliation.AllRanks.Global.InvariantIdeals

open Desingularization.LogRegularModels Compat.Torification
open Statement.RationalCharts

section Ts

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def derivationKerField (η : Derivation k E E) : IntermediateField k E where
  carrier := {x | η x = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq] at *
    rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  add_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq] at *
    rw [map_add, ha, hb, add_zero]
  algebraMap_mem' r := by
    simp only [Set.mem_setOf_eq]
    exact Derivation.map_algebraMap η r
  inv_mem' x hx := by
    simp only [Set.mem_setOf_eq] at *
    by_cases h0 : x = 0
    · rw [h0, inv_zero, map_zero]
    · have h1 : η (x * x⁻¹) = 0 := by rw [mul_inv_cancel₀ h0, Derivation.map_one_eq_zero]
      rw [Derivation.leibniz, hx, smul_zero, add_zero, smul_eq_mul] at h1
      rcases mul_eq_zero.1 h1 with h | h
      · exact absurd h h0
      · exact h

theorem derivation_ext_of_agree_on_chart [CharZero k] (K : IntermediateField k E) (hK : Algebra.IsAlgebraic K E)
    (C : Subalgebra k E) (hKC : K ≤ fractionFieldIn C) (θ₁ θ₂ : Derivation k E E) (h : ∀ c ∈ C, θ₁ c = θ₂ c) :
    θ₁ = θ₂ := by
  have hle : fractionFieldIn C ≤ derivationKerField (θ₁ - θ₂) := by
    apply IntermediateField.adjoin_le_iff.2
    intro c hc
    show (θ₁ - θ₂) c = 0
    rw [Derivation.sub_apply, h c hc, sub_self]
  apply derivation_ext_of_algebraic K hK
  intro a
  have : (θ₁ - θ₂) (a : E) = 0 := hle (hKC a.2)
  rw [Derivation.sub_apply, sub_eq_zero] at this
  exact this

def restrictDerivationSubalgebra (C : Subalgebra k E) (θ : Derivation k E E) (h : ∀ c ∈ C, θ c ∈ C) : Derivation k C C where
  toFun c := ⟨θ c, h c c.2⟩
  map_add' x y := by
    apply Subtype.ext
    simp
  map_smul' r x := by
    apply Subtype.ext
    simp
  map_one_eq_zero' := by
    apply Subtype.ext
    simp
  leibniz' x y := by
    apply Subtype.ext
    simp [Derivation.leibniz, smul_eq_mul]

theorem mem_foliationLogDerivationExtensions_iff (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (C : Subalgebra k E)
    (P : Set E) (θ : Derivation k E E) :
    θ ∈ foliationLogDerivationExtensions K F C P ↔
      θ ∈ extendedFoliation K F ∧ (∀ c ∈ C, θ c ∈ C) ∧ ∀ x ∈ C, x ∈ spanIn C P → θ x ∈ spanIn C P := by
  constructor
  · rintro ⟨hF, δ, hδ, hθ⟩
    refine ⟨hF, fun c hc => ?_, fun x hx hxP => ?_⟩
    · rw [hθ ⟨c, hc⟩]
      exact (δ ⟨c, hc⟩).2
    · rw [hθ ⟨x, hx⟩]
      exact hδ.2 ⟨x, hx⟩ hxP
  · rintro ⟨hF, hC, hP⟩
    refine ⟨hF, restrictDerivationSubalgebra C θ hC, ⟨⟨θ, hF, fun s => rfl⟩, fun x hx => hP x x.2 hx⟩, fun c => rfl⟩

theorem foliationLogDerivationExtensions_ext_of_agree [CharZero k] (K : IntermediateField k E) (hK : Algebra.IsAlgebraic K E)
    (F : Submodule K (Derivation k K K)) (C : Subalgebra k E) (P : Set E) (hKC : K ≤ fractionFieldIn C)
    (θ₁ θ₂ : Derivation k E E) (h : ∀ c ∈ C, θ₁ c = θ₂ c) : θ₁ = θ₂ :=
  derivation_ext_of_agree_on_chart K hK C hKC θ₁ θ₂ h

theorem tsharp_existsUnique_ext [CharZero k] (K : IntermediateField k E) (hK : Algebra.IsAlgebraic K E)
    (F : Submodule K (Derivation k K K)) (C : Subalgebra k E) (P : Set E) (hKC : K ≤ fractionFieldIn C)
    (δ : Derivation k C C) (hδ : δ ∈ foliationLogDerivations K F C P) :
    ∃! θ : Derivation k E E, θ ∈ foliationLogDerivationExtensions K F C P ∧ ∀ c : C, θ c = ((δ c : C) : E) := by
  obtain ⟨θ, hθF, hθ⟩ := hδ.1
  refine ⟨θ, ⟨⟨hθF, δ, hδ, hθ⟩, hθ⟩, fun θ' ⟨_, hθ'⟩ => ?_⟩
  apply derivation_ext_of_agree_on_chart K hK C hKC
  intro c hc
  rw [hθ' ⟨c, hc⟩, hθ ⟨c, hc⟩]

end Ts

end Foliation.AllRanks.Global.InvariantIdeals
