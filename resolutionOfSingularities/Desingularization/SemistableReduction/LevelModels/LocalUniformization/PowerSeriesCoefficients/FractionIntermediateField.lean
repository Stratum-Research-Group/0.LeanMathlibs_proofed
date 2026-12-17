import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal}

theorem exists_mul_algebraMap_eq {A : Type*} [CommRing A] [Nontrivial A] [Algebra k A] [Algebra vk.integer A] [IsScalarTower vk.integer k A]
    (S : Subalgebra vk.integer A) (c : k) : ∃ n ∈ S, ∃ d ∈ S, d ≠ 0 ∧ d * algebraMap k A c = n := by
  have hm : ∀ x : k, vk x ≤ 1 → algebraMap k A x ∈ S := fun x hx => by
    have h := S.algebraMap_mem (⟨x, hx⟩ : vk.integer)
    rw [IsScalarTower.algebraMap_apply vk.integer k A] at h
    exact h
  rcases le_total (vk c) 1 with h | h
  · exact ⟨_, hm c h, 1, S.one_mem, one_ne_zero, one_mul _⟩
  · have hc0 : c ≠ 0 := by rintro rfl; simp at h
    have h' : vk c⁻¹ ≤ 1 := by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h
    refine ⟨1, S.one_mem, _, hm c⁻¹ h', ?_, ?_⟩
    · exact (map_ne_zero_iff _ (algebraMap k A).injective).2 (inv_ne_zero hc0)
    · rw [← map_mul, inv_mul_cancel₀ hc0, map_one]

variable {K : Type u} [Field K] [Algebra k K]

def fractionIntermediateField (B : Subalgebra vk.integer K) : IntermediateField k K where
  carrier := {x | ∃ a ∈ B, ∃ b ∈ B, b ≠ 0 ∧ x = a / b}
  mul_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
    exact ⟨a * c, B.mul_mem ha hc, b * d, B.mul_mem hb hd, mul_ne_zero hb0 hd0, by rw [div_mul_div_comm]⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
    exact ⟨a * d + b * c, B.add_mem (B.mul_mem ha hd) (B.mul_mem hb hc), b * d, B.mul_mem hb hd,
      mul_ne_zero hb0 hd0, by rw [div_add_div _ _ hb0 hd0]⟩
  algebraMap_mem' := by
    intro c
    obtain ⟨n, hn, d, hd, hd0, e⟩ := exists_mul_algebraMap_eq B c
    exact ⟨n, hn, d, hd, hd0, by rw [← e, mul_div_cancel_left₀ _ hd0]⟩
  inv_mem' := by
    rintro _ ⟨a, ha, b, hb, hb0, rfl⟩
    by_cases ha0 : a = 0
    · exact ⟨0, B.zero_mem, 1, B.one_mem, one_ne_zero, by simp [ha0]⟩
    · exact ⟨b, hb, a, ha, ha0, by rw [inv_div]⟩

theorem mem_fractionIntermediateField_iff {B : Subalgebra vk.integer K} {x : K} : x ∈ fractionIntermediateField B ↔ ∃ a ∈ B, ∃ b ∈ B, b ≠ 0 ∧ x = a / b := Iff.rfl
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
