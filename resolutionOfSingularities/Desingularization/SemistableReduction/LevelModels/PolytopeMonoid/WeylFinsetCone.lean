import Desingularization.SemistableReduction.LevelModels.PolytopeMonoid.FourierMotzkinStep

open scoped BigOperators

namespace Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids

section
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

theorem exists_fourierMotzkin_elimination (V : Finset σ) : ∀ A : Finset (σ → ℚ), ∃ B : Finset (σ → ℚ), (∀ b ∈ B, ∀ v ∈ V, b v = 0) ∧
    ∀ z : σ → ℚ, (∃ w : σ → ℚ, (∀ i, i ∉ V → w i = z i) ∧ ∀ a ∈ A, 0 ≤ dotProduct a w) ↔ ∀ b ∈ B, 0 ≤ dotProduct b z := by
  classical
  induction V using Finset.induction_on with
  | empty =>
    intro A
    refine ⟨A, by simp, fun z => ⟨fun ⟨w, hw, hA⟩ => ?_, fun h => ⟨z, fun _ _ => rfl, h⟩⟩⟩
    have : w = z := funext fun i => hw i (Finset.notMem_empty i)
    rw [← this]; exact hA
  | insert v V hv ih =>
    intro A
    obtain ⟨B1, hB1, hB1e⟩ := ih A
    refine ⟨fourierMotzkinStep B1 v, fun b hb u hu => ?_, fun z => ?_⟩
    · rcases Finset.mem_insert.1 hu with rfl | hu
      · exact fourierMotzkinStep_apply_eq_zero B1 u b hb
      · rcases Finset.mem_union.1 hb with h | h
        · exact hB1 b (Finset.mem_filter.1 h).1 u hu
        · obtain ⟨⟨a, b'⟩, hab, rfl⟩ := Finset.mem_image.1 h
          obtain ⟨ha, hb'⟩ := Finset.mem_product.1 hab
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            hB1 a (Finset.mem_filter.1 ha).1 u hu, hB1 b' (Finset.mem_filter.1 hb').1 u hu]
          ring
    · rw [← exists_nonneg_dotProduct_update_iff_fourierMotzkinStep B1 v z]
      constructor
      · rintro ⟨w, hw, hA⟩
        refine ⟨w v, (hB1e (Function.update z v (w v))).1 ⟨w, fun i hi => ?_, hA⟩⟩
        by_cases hiv : i = v
        · subst hiv; simp
        · rw [Function.update_of_ne hiv]; exact hw i (by simp [hiv, hi])
      · rintro ⟨y, hy⟩
        obtain ⟨w, hw, hA⟩ := (hB1e (Function.update z v y)).2 hy
        refine ⟨w, fun i hi => ?_, hA⟩
        have hiv : i ≠ v := fun h => hi (h ▸ Finset.mem_insert_self _ _)
        rw [hw i (fun h => hi (Finset.mem_insert_of_mem h)), Function.update_of_ne hiv]
end

end Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids
