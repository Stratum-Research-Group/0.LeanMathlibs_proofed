import Desingularization.LogResolution.PurelyInseparableApproximation.SubstitutionSeriesResidue
namespace Desingularization.LogResolution.DeckTransformations.ShiftedMonomials

lemma exists_mul_mem_of_mem_subfieldClosure {F : Type*} [Field F] (S : Subring F) {ι : Type*} (s : Finset ι) (w : ι → F)
    (hw : ∀ i ∈ s, w i ∈ Subfield.closure (S : Set F)) : ∃ d ∈ S, d ≠ 0 ∧ ∀ i ∈ s, d * w i ∈ S := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, S.one_mem, one_ne_zero, fun i hi => by simp at hi⟩
  | insert a s ha ih =>
    obtain ⟨d, hdS, hd0, hd⟩ := ih fun i hi => hw i (Finset.mem_insert_of_mem hi)
    obtain ⟨y, hy, z, hz, hyz⟩ := Subfield.mem_closure_iff.1 (hw a (Finset.mem_insert_self _ _))
    rw [Subring.closure_eq] at hy hz
    by_cases hz0 : z = 0
    · refine ⟨d, hdS, hd0, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [← hyz, hz0, div_zero, mul_zero]; exact S.zero_mem
      · exact hd i hi
    · refine ⟨d * z, S.mul_mem hdS hz, mul_ne_zero hd0 hz0, fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [← hyz, mul_assoc, mul_div_cancel₀ _ hz0]; exact S.mul_mem hdS hy
      · rw [mul_comm d z, mul_assoc]; exact S.mul_mem hz (hd i hi)

end Desingularization.LogResolution.DeckTransformations.ShiftedMonomials
