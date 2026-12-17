import Desingularization.SemistableReduction.AbhyankarInequality.LeadingTermApproximation
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.ImmediateExtensions.SumOfDistinctValues
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

variable (w) in
def IsSumOfDistinctValues (T : Set Ω) (r : Ω) : Prop :=
  ∃ s : Finset Ω, (↑s : Set Ω) ⊆ T ∧ (∀ t ∈ s, ∀ t' ∈ s, w t = w t' → t = t') ∧ r = ∑ t ∈ s, t

open Classical in
lemma valuation_injOn_insert {s : Finset Ω} {x : Ω} (hinj : ∀ a ∈ s, ∀ b ∈ s, w a = w b → a = b)
    (hx : ∀ b ∈ s, w b ≠ w x) : ∀ a ∈ insert x s, ∀ b ∈ insert x s, w a = w b → a = b := by
  classical
  intro a ha b hb hab
  rw [Finset.mem_insert] at ha hb
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · rfl
  · exact absurd hab.symm (hx b hb)
  · exact absurd hab (hx a ha)
  · exact hinj a ha b hb hab

lemma isSumOfDistinctValues_zero (T : Set Ω) : IsSumOfDistinctValues w T 0 := ⟨∅, by simp, by simp, by simp⟩

lemma isSumOfDistinctValues_add_mem {κ : IntermediateField k Ω} {T : Set Ω} (hT : IsTermSystem w κ T) {r t : Ω}
    (hr : IsSumOfDistinctValues w T r) (ht : t ∈ T) : IsSumOfDistinctValues w T (r + t) := by
  classical
  obtain ⟨s, hsT, hinj, rfl⟩ := hr
  by_cases h : ∃ s₀ ∈ s, w s₀ = w t
  · obtain ⟨s₀, hs₀, hw₀⟩ := h
    have hs₀T := hsT hs₀
    have hs₀0 := ne_zero_of_mem hT hs₀T
    have hq : t / s₀ ∈ κ := div_mem_of_valuation_eq hT ht hs₀T hw₀.symm
    have hsplit : ∑ x ∈ s, x = s₀ + ∑ x ∈ s.erase s₀, x := (Finset.add_sum_erase s _ hs₀).symm
    have herase_ne : ∀ b ∈ s.erase s₀, w b ≠ w s₀ := by
      intro b hb hbw
      exact (Finset.ne_of_mem_erase hb) (hinj b (Finset.mem_of_mem_erase hb) s₀ hs₀ hbw)
    have hinj' : ∀ a ∈ s.erase s₀, ∀ b ∈ s.erase s₀, w a = w b → a = b :=
      fun a ha b hb => hinj a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)
    have hsubT : (↑(s.erase s₀) : Set Ω) ⊆ T :=
      fun x hx => hsT (Finset.mem_of_mem_erase (Finset.mem_coe.1 hx))
    by_cases hc : s₀ + t = 0
    · refine ⟨s.erase s₀, hsubT, hinj', ?_⟩
      rw [hsplit, add_assoc, add_comm (∑ x ∈ s.erase s₀, x), ← add_assoc, hc, zero_add]
    · have hfac : s₀ + t = s₀ * (1 + t / s₀) := by field_simp
      have h1q : 1 + t / s₀ ≠ 0 := fun h0 => hc (by rw [hfac, h0, mul_zero])
      have hcT := hT.1 _ (κ.add_mem κ.one_mem hq) h1q
      have hnT : s₀ + t ∈ T := hfac ▸ hT.2.2.1 _ hs₀T _ hcT.2
      have hnw : w (s₀ + t) = w s₀ := by rw [hfac, map_mul, hcT.1, mul_one]
      have hnot : s₀ + t ∉ s.erase s₀ := fun hm => herase_ne _ hm hnw
      refine ⟨insert (s₀ + t) (s.erase s₀), ?_,
        valuation_injOn_insert hinj' (fun b hb => hnw ▸ herase_ne b hb), ?_⟩
      · rw [Finset.coe_insert]; exact Set.insert_subset hnT hsubT
      · rw [Finset.sum_insert hnot, hsplit]; ring
  · push Not at h
    have hnot : t ∉ s := fun hm => h t hm rfl
    refine ⟨insert t s, ?_, valuation_injOn_insert hinj h, ?_⟩
    · rw [Finset.coe_insert]; exact Set.insert_subset ht hsT
    · rw [Finset.sum_insert hnot, add_comm]

lemma isSumOfDistinctValues_add_sum {κ : IntermediateField k Ω} {T : Set Ω} (hT : IsTermSystem w κ T) {ι : Type*}
    (F : Finset ι) (g : ι → Ω) (hg : ∀ i ∈ F, g i ∈ T) {r : Ω} (hr : IsSumOfDistinctValues w T r) :
    IsSumOfDistinctValues w T (r + ∑ i ∈ F, g i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using hr
  | insert a F ha ih =>
    rw [Finset.sum_insert ha, add_comm (g a), ← add_assoc]
    exact isSumOfDistinctValues_add_mem hT (ih (fun i hi => hg i (Finset.mem_insert_of_mem hi)))
      (hg a (Finset.mem_insert_self a F))

lemma isSumOfDistinctValues_sum {κ : IntermediateField k Ω} {T : Set Ω} (hT : IsTermSystem w κ T) {ι : Type*}
    (F : Finset ι) (g : ι → Ω) (hg : ∀ i ∈ F, g i ∈ T) : IsSumOfDistinctValues w T (∑ i ∈ F, g i) := by
  simpa using isSumOfDistinctValues_add_sum hT F g hg (isSumOfDistinctValues_zero T)

lemma isSumOfDistinctValues_add {κ : IntermediateField k Ω} {T : Set Ω} (hT : IsTermSystem w κ T) {r r' : Ω}
    (hr : IsSumOfDistinctValues w T r) (hr' : IsSumOfDistinctValues w T r') : IsSumOfDistinctValues w T (r + r') := by
  obtain ⟨s, hsT, _, rfl⟩ := hr'
  exact isSumOfDistinctValues_add_sum hT s id (fun i hi => hsT hi) hr

lemma isSumOfDistinctValues_mul {κ : IntermediateField k Ω} {T : Set Ω} (hT : IsTermSystem w κ T) {r r' : Ω}
    (hr : IsSumOfDistinctValues w T r) (hr' : IsSumOfDistinctValues w T r') : IsSumOfDistinctValues w T (r * r') := by
  obtain ⟨s, hsT, _, rfl⟩ := hr
  obtain ⟨s', hsT', _, rfl⟩ := hr'
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  exact isSumOfDistinctValues_sum hT _ _ (fun i hi => hT.2.2.1 _ (hsT (Finset.mem_product.1 hi).1) _
    (hsT' (Finset.mem_product.1 hi).2))

lemma isSumOfDistinctValues_of_mem_adjoin {κ : IntermediateField k Ω} {T : Set Ω} (hT : IsTermSystem w κ T) {r : Ω}
    (hr : r ∈ Algebra.adjoin k T) : IsSumOfDistinctValues w T r := by
  refine Algebra.adjoin_induction (fun x hx => ?_) (fun c => ?_) (fun x y _ _ hx hy => ?_)
    (fun x y _ _ hx hy => ?_) hr
  · simpa using isSumOfDistinctValues_add_mem hT (isSumOfDistinctValues_zero T) hx
  · by_cases hc : c = 0
    · rw [hc, map_zero]; exact isSumOfDistinctValues_zero T
    · have h0 : algebraMap k Ω c ≠ 0 := (map_ne_zero _).2 hc
      simpa using isSumOfDistinctValues_add_mem hT (isSumOfDistinctValues_zero T) (hT.1 _ (κ.algebraMap_mem c) h0).2
  · exact isSumOfDistinctValues_add hT hx hy
  · exact isSumOfDistinctValues_mul hT hx hy

lemma exists_mem_valuation_sub_lt_of_isSumOfDistinctValues {κ : IntermediateField k Ω} {T : Set Ω} (hT : IsTermSystem w κ T) {r : Ω}
    (hr : IsSumOfDistinctValues w T r) (h0 : r ≠ 0) : ∃ t ∈ T, w (r - t) < w r := by
  classical
  obtain ⟨s, hsT, hinj, rfl⟩ := hr
  have hne : s.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; rintro rfl; exact h0 (by simp)
  obtain ⟨t, hts, hmax⟩ := s.exists_max_image (fun x => w x) hne
  have ht0 := ne_zero_of_mem hT (hsT hts)
  have hlt : w (∑ x ∈ s, x - t) < w t := by
    rw [← Finset.add_sum_erase s _ hts, add_sub_cancel_left]
    refine Valuation.map_sum_lt w ((w.ne_zero_iff).2 ht0) (fun x hx => ?_)
    refine lt_of_le_of_ne (hmax x (Finset.mem_of_mem_erase hx)) (fun h => ?_)
    exact (Finset.ne_of_mem_erase hx) (hinj x (Finset.mem_of_mem_erase hx) t hts h)
  have hweq : w (∑ x ∈ s, x) = w t := Valuation.map_eq_of_sub_lt w hlt
  exact ⟨t, hsT hts, hweq ▸ hlt⟩

end Desingularization.SemistableReduction.ImmediateExtensions.SumOfDistinctValues
