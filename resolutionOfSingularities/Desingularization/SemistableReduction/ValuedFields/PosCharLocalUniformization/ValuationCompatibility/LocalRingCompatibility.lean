import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationCompatibility.SemistableNormalForm
open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm

theorem compatibility_of_isLocalRing (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) :
    linkOfFace p w C := by
  intro hp hS r s x W θ K _ _ hO z hz hI
  have : CharP Ω p := hS.1
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨c, hcK, hca⟩ := hO.1 _ hz
  let I0 : Fin r ⊕ Fin s → Fin p := fun _ => ⟨0, hp.pos⟩
  have ht0 : uniformizerMonomial (Sum.elim x W) I0 = 1 := by simp [uniformizerMonomial, I0]
  have key : ∀ v0 : Ω, ∑ I, uniformizerMonomial (Sum.elim x W) I * (if I = I0 then v0 else c I) ^ p =
      v0 ^ p + (z ^ p - c I0 ^ p) := by
    intro v0
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ I0)]
    simp only [ht0, one_mul]
    congr 1
    rw [Finset.sum_congr rfl (g := fun I => uniformizerMonomial (Sum.elim x W) I * c I ^ p)
      (fun I hI => by rw [if_neg (Finset.ne_of_mem_erase hI)])]
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ I0), ← hca, ht0, one_mul]
  have hK' : ∀ v0 ∈ K, ∀ I, (if I = I0 then v0 else c I) ∈ K := by
    intro v0 hv I
    split_ifs
    · exact hv
    · exact hcK I
  by_cases hz0 : z - c I0 = 0
  · rw [sub_eq_zero.mp hz0]; exact hcK I0
  have hmem : z - c I0 ∈ IntermediateField.adjoin K ({z} : Set Ω) := by
    refine sub_mem (IntermediateField.subset_adjoin K _ (Set.mem_singleton z)) ?_
    simpa using (IntermediateField.adjoin K ({z} : Set Ω)).algebraMap_mem ⟨c I0, hcK I0⟩
  obtain ⟨b, hbK, hb⟩ := hI _ hmem hz0
  have hp0 : p ≠ 0 := hp.ne_zero
  have hlt : w (z ^ p - c I0 ^ p - b ^ p) < w (z ^ p - c I0 ^ p) := by
    have h1 : z ^ p - c I0 ^ p - b ^ p = (z - c I0 - b) ^ p := by
      rw [sub_pow_char, sub_pow_char]
    have h2 : z ^ p - c I0 ^ p = (z - c I0) ^ p := by rw [sub_pow_char]
    rw [h1, h2, map_pow, map_pow]
    exact pow_lt_pow_left₀ hb (by positivity) hp0
  have hge : w (z ^ p - c I0 ^ p) ≤ w (z ^ p - c I0 ^ p - b ^ p) := by
    have e0 := key 0
    have eb := key (-b)
    rw [zero_pow hp0, zero_add] at e0
    have hneg : (-b) ^ p = -(b ^ p) := by
      have h3 : ((0 : Ω) - b) ^ p = 0 ^ p - b ^ p := by rw [sub_pow_char]
      simpa [zero_pow hp0] using h3
    rw [hneg] at eb
    have eb' : z ^ p - c I0 ^ p - b ^ p =
        ∑ I, uniformizerMonomial (Sum.elim x W) I * (if I = I0 then -b else c I) ^ p := by
      rw [eb]; ring
    rw [eb', ← e0, hO.2 _ (hK' 0 (zero_mem K)), hO.2 _ (hK' (-b) (neg_mem hbK))]
    refine Finset.sup_mono_fun fun I _ => ?_
    by_cases h : I = I0
    · simp [h, zero_pow hp0]
    · simp [h]
  exact absurd (lt_of_le_of_lt hge hlt) (lt_irrefl _)

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm
