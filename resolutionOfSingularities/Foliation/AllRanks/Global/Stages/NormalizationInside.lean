import Foliation.AllRanks.Global.Stages.StageSystemAssembly

noncomputable section

namespace Foliation.AllRanks.Global.Stages

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem mem_normE_iff (C : Subalgebra k E) (x : E) :
    x ∈ normE C ↔ IsIntegral C x ∧ x ∈ IntermediateField.adjoin k (C : Set E) :=
  Iff.rfl

theorem self_le_normE (C : Subalgebra k E) : C ≤ normE C := by
  intro x hx
  rw [mem_normE_iff]
  refine ⟨?_, IntermediateField.subset_adjoin k (C : Set E) hx⟩
  have : x = algebraMap C E ⟨x, hx⟩ := rfl
  rw [this]
  exact isIntegral_algebraMap

theorem mem_of_isIntegral_of_mem_adjoin_of_isNormalDomE {C B : Subalgebra k E} (hCB : C ≤ B) (hB : IsNormalDomE B) {x : E}
    (hxi : IsIntegral B x) (hxa : x ∈ IntermediateField.adjoin k (C : Set E)) : x ∈ B := by
  rw [IntermediateField.mem_adjoin_iff_div] at hxa
  obtain ⟨r, hr, s, hs, rfl⟩ := hxa
  rw [Algebra.adjoin_eq] at hr hs
  by_cases h0 : s = 0
  · rw [h0, div_zero]; exact B.zero_mem
  · exact hB.2 _ ⟨r, hCB hr, s, hCB hs, h0, rfl⟩ hxi

theorem normE_le_of_isNormalDomE {C B : Subalgebra k E} (hCB : C ≤ B) (hB : IsNormalDomE B) : normE C ≤ B := by
  intro x hx
  rw [mem_normE_iff] at hx
  obtain ⟨hi, ha⟩ := hx
  have hi' : IsIntegral B x := by
    let _ : Algebra C B := (Subalgebra.inclusion hCB).toRingHom.toAlgebra
    have : IsScalarTower C B E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    exact hi.tower_top
  exact mem_of_isIntegral_of_mem_adjoin_of_isNormalDomE hCB hB hi' ha

theorem normE_eq_self {B : Subalgebra k E} (hB : IsNormalDomE B) : normE B = B :=
  le_antisymm (normE_le_of_isNormalDomE le_rfl hB) (self_le_normE B)

end Foliation.AllRanks.Global.Stages
