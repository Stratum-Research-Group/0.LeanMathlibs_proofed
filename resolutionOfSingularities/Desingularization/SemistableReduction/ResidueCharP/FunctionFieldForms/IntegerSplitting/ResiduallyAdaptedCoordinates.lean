import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerSplitting.FormFieldChart
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormsOverSubfield
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield

theorem exists_residually_adapted_coordinates {k : Type u} [Field k] (vk : Valuation k ℝ≥0) (F : Subfield k) :
    ∀ (m : ℕ) (e : Fin (m + 1) → k), e 0 = 1 → (∀ j, vk (e j) ≤ 1) →
    ∃ t : Fin (m + 1) → k, t 0 = 1 ∧ (∀ j, t j ∈ F ∧ vk (t j) ≤ 1) ∧
      ∀ a : Fin (m + 1) → k, (∀ j, a j ∈ F ∧ vk (a j) ≤ 1) → vk (∑ j, a j * e j) < 1 → vk (∑ j, a j * t j) < 1 := by
  intro m
  induction m with
  | zero =>
    intro e he0 _
    refine ⟨fun _ => 1, rfl, fun _ => ⟨F.one_mem, by simp⟩, fun a _ ha => ?_⟩
    simpa [Fin.sum_univ_one, he0] using ha
  | succ m ih =>
    intro e he0 he1
    obtain ⟨t', ht'0, ht'F, ht'⟩ := ih (fun j => e j.castSucc) he0 (fun j => he1 _)
    have hsplit : ∀ (a t : Fin (m + 1 + 1) → k), ∑ j, a j * t j = ∑ j : Fin (m + 1), a j.castSucc * t j.castSucc + a (Fin.last _) * t (Fin.last _) :=
      fun a t => Fin.sum_univ_castSucc _
    by_cases hdep : ∃ b : Fin (m + 1) → k, (∀ j, b j ∈ F ∧ vk (b j) ≤ 1) ∧
        vk (e (Fin.last _) - ∑ j, b j * e j.castSucc) < 1
    · obtain ⟨b, hbF, hb⟩ := hdep
      refine ⟨Fin.snoc t' (∑ j, b j * t' j), ?_, ?_, ?_⟩
      · have : (0 : Fin (m + 1 + 1)) = (0 : Fin (m + 1)).castSucc := rfl
        rw [this, Fin.snoc_castSucc]; exact ht'0
      · refine Fin.lastCases ?_ (fun j => ?_)
        · rw [Fin.snoc_last]
          refine ⟨F.sum_mem fun j _ => F.mul_mem (hbF j).1 (ht'F j).1, ?_⟩
          exact vk.map_sum_le fun j _ => by rw [map_mul]; exact mul_le_one' (hbF j).2 (ht'F j).2
        · rw [Fin.snoc_castSucc]; exact ht'F j
      · intro a haF ha
        have hrew : ∑ j, a j * (Fin.snoc t' (∑ j, b j * t' j) : Fin (m + 1 + 1) → k) j =
            ∑ j : Fin (m + 1), (a j.castSucc + a (Fin.last _) * b j) * t' j := by
          rw [hsplit]
          simp only [Fin.snoc_castSucc, Fin.snoc_last, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
        rw [hrew]
        refine ht' _ (fun j => ⟨F.add_mem (haF _).1 (F.mul_mem (haF _).1 (hbF j).1), ?_⟩) ?_
        · exact (vk.map_add _ _).trans (max_le (haF _).2 (by rw [map_mul]; exact mul_le_one' (haF _).2 (hbF j).2))
        · have h2 : ∑ j : Fin (m + 1), (a j.castSucc + a (Fin.last _) * b j) * e j.castSucc =
              ∑ j, a j * e j - a (Fin.last _) * (e (Fin.last _) - ∑ j, b j * e j.castSucc) := by
            rw [hsplit]
            simp only [add_mul, Finset.sum_add_distrib, mul_sub, Finset.mul_sum]
            have : ∀ j : Fin (m + 1), a (Fin.last _) * b j * e j.castSucc = a (Fin.last _) * (b j * e j.castSucc) := fun j => by ring
            simp only [this]
            ring
          rw [h2]
          refine lt_of_le_of_lt (vk.map_sub _ _) (max_lt ha ?_)
          rw [map_mul]
          exact lt_of_le_of_lt (mul_le_of_le_one_left' (haF _).2) hb
    · refine ⟨Fin.snoc t' 0, ?_, ?_, ?_⟩
      · have : (0 : Fin (m + 1 + 1)) = (0 : Fin (m + 1)).castSucc := rfl
        rw [this, Fin.snoc_castSucc]; exact ht'0
      · refine Fin.lastCases ?_ (fun j => ?_)
        · rw [Fin.snoc_last]; exact ⟨F.zero_mem, by simp⟩
        · rw [Fin.snoc_castSucc]; exact ht'F j
      · intro a haF ha
        rw [hsplit]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, mul_zero, add_zero]
        by_cases hl : vk (a (Fin.last _)) < 1
        · refine ht' _ (fun j => haF _) ?_
          have h2 : ∑ j : Fin (m + 1), a j.castSucc * e j.castSucc = ∑ j, a j * e j - a (Fin.last _) * e (Fin.last _) := by
            rw [hsplit]; ring
          rw [h2]
          refine lt_of_le_of_lt (vk.map_sub _ _) (max_lt ha ?_)
          rw [map_mul]
          exact lt_of_le_of_lt (mul_le_of_le_one_right' (he1 _)) hl
        · exfalso
          have hl1 : vk (a (Fin.last _)) = 1 := le_antisymm (haF _).2 (not_lt.mp hl)
          have hl0 : a (Fin.last _) ≠ 0 := by
            intro h0; rw [h0, map_zero] at hl1; exact zero_ne_one hl1
          apply hdep
          refine ⟨fun j => -(a j.castSucc) / a (Fin.last _), fun j => ⟨F.div_mem (F.neg_mem (haF _).1) (haF _).1, ?_⟩, ?_⟩
          · rw [map_div₀, hl1, div_one, Valuation.map_neg]; exact (haF _).2
          · have h2 : e (Fin.last _) - ∑ j : Fin (m + 1), -(a j.castSucc) / a (Fin.last _) * e j.castSucc =
                (∑ j, a j * e j) / a (Fin.last _) := by
              rw [hsplit, add_div, Finset.sum_div, sub_eq_add_neg, ← Finset.sum_neg_distrib, add_comm]
              congr 1
              · refine Finset.sum_congr rfl fun j _ => ?_
                ring
              · rw [mul_div_cancel_left₀ _ hl0]
            rw [h2, map_div₀, hl1, div_one]; exact ha

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_sum_integerImage_of_inclusion_eq_sum (L : FunctionFieldFormOver g B K) {n : ℕ} (c : Fin n → g.Eb)
    (hc : ∀ p, g.vE (c p) ≤ 1) (u : Fin n → L.FormField) (y : L.FormField)
    (h : L.incl y = ∑ p, algebraMap g.Eb K (c p) * L.incl (u p)) :
    ∃ b : Fin n → L.FormField, (∀ p, b p ∈ L.integerImage) ∧ (∀ p, g.vE (c p) < 1 → ∃ b' ∈ L.integerImage, b p = L.uniformizerForm * b') ∧
      y = ∑ p, b p * u p := by
  obtain ⟨m', e, a, he0, heb, hind, haE, hca⟩ := integersSplitOverLevelIntegersOverSubfield kk g B L.toDiscreteSubfieldOver n c hc
  obtain ⟨t, ht0, htF, ht⟩ := exists_residually_adapted_coordinates g.vE L.E m' e he0 heb
  choose a' ha' using fun i j => L.exists_inclusion_eq_algebraMap_of_mem_subfield (a i j) (haE i j).1
  set z : Fin (m' + 1) → L.FormField := fun j => ∑ i, a' i j * u i with hz'
  have hz : ∀ j, L.incl (z j) = ∑ i, algebraMap g.Eb K (a i j) * L.incl (u i) := by
    intro j; simp only [hz', map_sum, map_mul, ha']
  have hy' : L.incl y = ∑ j, algebraMap g.Eb K (e j) * L.incl (z j) := by
    rw [h]
    simp only [hz, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hca i, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]; ring
  have hrel : ∑ j, algebraMap g.Eb K (e j) * L.incl (z j - if j = 0 then y else 0) = 0 := by
    have h2 : ∀ j, algebraMap g.Eb K (e j) * L.incl (if j = 0 then y else 0) = if j = 0 then L.incl y else 0 := by
      intro j
      split_ifs with h
      · subst h; rw [he0, map_one, one_mul]
      · rw [map_zero, mul_zero]
    simp only [map_sub, mul_sub, Finset.sum_sub_distrib, ← hy']
    rw [Finset.sum_congr rfl (fun j _ => h2 j), Finset.sum_ite_eq']
    simp
  have h3 := linearIndepOverFieldFormOverSubfield kk g B K L (m' + 1) e _ hind hrel
  have hzj : ∀ j, z j = if j = 0 then y else 0 := fun j => sub_eq_zero.mp (h3 j)
  set s : Fin n → g.Eb := fun i => ∑ j, a i j * t j with hs
  have hsE : ∀ i, s i ∈ L.E ∧ g.vE (s i) ≤ 1 := fun i =>
    ⟨L.E.sum_mem fun j _ => L.E.mul_mem (haE i j).1 (htF j).1,
      g.vE.map_sum_le fun j _ => by rw [map_mul]; exact mul_le_one' (haE i j).2 (htF j).2⟩
  choose b hb using fun i => L.exists_inclusion_eq_algebraMap_of_mem_subfield (s i) (hsE i).1
  refine ⟨b, fun i => ⟨s i, (hsE i).1, (hsE i).2, hb i⟩, ?_, ?_⟩
  · intro p hp
    have hlt : g.vE (s p) < 1 := ht (a p) (fun j => haE p j) (by rw [← hca p]; exact hp)
    obtain ⟨w, hwE, hw1, hsw⟩ := L.unif (s p) (hsE p).1 hlt
    obtain ⟨b', hb'⟩ := L.exists_inclusion_eq_algebraMap_of_mem_subfield w hwE
    refine ⟨b', ⟨w, hwE, hw1, hb'⟩, L.incl.injective ?_⟩
    rw [map_mul, hb, hb', L.inclusion_uniformizerForm, hsw, map_mul]
  · apply L.incl.injective
    have h4 : ∀ j, algebraMap g.Eb K (t j) * L.incl (z j) = if j = 0 then L.incl y else 0 := by
      intro j
      rw [hzj j]
      split_ifs with hj
      · subst hj; rw [ht0, map_one, one_mul]
      · rw [map_zero, mul_zero]
    have hsum0 : ∑ j, algebraMap g.Eb K (t j) * L.incl (z j) = L.incl y := by
      rw [Finset.sum_congr rfl (fun j _ => h4 j), Finset.sum_ite_eq']
      simp
    rw [← hsum0, map_sum]
    simp only [map_mul, hb, hz, hs, map_sum, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring

end

end Desingularization.SemistableReduction.LevelIdeals.FormsOverSubfield
