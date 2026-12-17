import Desingularization.SemistableReduction.ImmediateRadicialExtensions.GeneratorMultiplicationMatrix
open Polynomial

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.OpenFiniteFibers

section
open Finset

variable {Ω : Type*} [NormedField Ω] [IsUltrametricDist Ω] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem prod_lt_pow_card_of_lt {s : Finset ι} (hs : s.Nonempty) {f : ι → ℝ} {δ : ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i < δ) : ∏ i ∈ s, f i < δ ^ s.card := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using (hf a (by simp)).2
  | cons a t ha ht ih =>
    rw [prod_cons, card_cons, pow_succ']
    have ha' := hf a (mem_cons_self a t)
    have hrest := ih fun i hi => hf i (mem_cons_of_mem hi)
    have hδ : 0 < δ := lt_of_le_of_lt ha'.1 ha'.2
    calc f a * ∏ i ∈ t, f i ≤ f a * δ ^ t.card := mul_le_mul_of_nonneg_left hrest.le ha'.1
      _ < δ * δ ^ t.card := mul_lt_mul_of_pos_right ha'.2 (pow_pos hδ _)

theorem coeff_prod_X_add_C_eq_sum_powersetCard (s : ι → Ω) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    (∏ i, (X + Polynomial.C (s i))).coeff k =
      ∑ t ∈ (univ : Finset ι).powersetCard (Fintype.card ι - k), ∏ i ∈ t, s i := by
  rw [Finset.prod_X_add_C_coeff _ _ (by simpa using hk), card_univ]

theorem norm_coeff_zero_prod_X_add_C (s : ι → Ω) :
    ‖(∏ i, (X + Polynomial.C (s i))).coeff 0‖ = ∏ i, ‖s i‖ := by
  rw [coeff_prod_X_add_C_eq_sum_powersetCard s (Nat.zero_le _), Nat.sub_zero, ← card_univ, powersetCard_self, sum_singleton,
    norm_prod]

theorem norm_coeff_mul_pow_le_norm_coeff_zero_of_le_norm (s : ι → Ω) {δ : ℝ} (hδ : 0 < δ) (hs : ∀ i, δ ≤ ‖s i‖) {k : ℕ}
    (hk : k ≤ Fintype.card ι) :
    ‖(∏ i, (X + Polynomial.C (s i))).coeff k‖ * δ ^ k ≤ ‖(∏ i, (X + Polynomial.C (s i))).coeff 0‖ := by
  rw [norm_coeff_zero_prod_X_add_C, ← le_div_iff₀ (pow_pos hδ k), coeff_prod_X_add_C_eq_sum_powersetCard s hk]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (div_nonneg (prod_nonneg fun i _ => norm_nonneg _) (pow_pos hδ k).le) fun t ht => ?_
  rw [mem_powersetCard] at ht
  rw [le_div_iff₀ (pow_pos hδ k), norm_prod]
  have hc : tᶜ.card = k := by rw [card_compl, ht.2]; omega
  calc (∏ i ∈ t, ‖s i‖) * δ ^ k = (∏ i ∈ t, ‖s i‖) * ∏ i ∈ tᶜ, δ := by
        rw [prod_const, hc]
    _ ≤ (∏ i ∈ t, ‖s i‖) * ∏ i ∈ tᶜ, ‖s i‖ :=
        mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => hδ.le) fun i _ => hs i)
          (prod_nonneg fun i _ => norm_nonneg _)
    _ = ∏ i, ‖s i‖ := prod_mul_prod_compl t _

theorem prod_norm_lt_of_card_eq_of_ne (s : ι → Ω) {δ : ℝ} (hδ : 0 < δ) {T₀ t : Finset ι}
    (hT : ∀ i, i ∈ T₀ ↔ δ ≤ ‖s i‖) (hc : t.card = T₀.card) (hne : t ≠ T₀) :
    ∏ i ∈ t, ‖s i‖ < ∏ i ∈ T₀, ‖s i‖ := by
  rw [← prod_inter_mul_prod_sdiff t T₀, ← prod_inter_mul_prod_sdiff T₀ t, inter_comm T₀ t]
  have hpos : 0 < ∏ i ∈ t ∩ T₀, ‖s i‖ :=
    prod_pos fun i hi => lt_of_lt_of_le hδ ((hT i).1 (mem_inter.1 hi).2)
  refine mul_lt_mul_of_pos_left ?_ hpos
  have hne' : (t \ T₀).Nonempty := by
    rw [nonempty_iff_ne_empty, Ne, sdiff_eq_empty_iff_subset]
    exact fun hs => hne (eq_of_subset_of_card_le hs hc.ge)
  have hcard : (t \ T₀).card = (T₀ \ t).card := by
    have h1 := card_sdiff_add_card_inter t T₀
    have h2 := card_sdiff_add_card_inter T₀ t
    rw [inter_comm] at h2; omega
  calc ∏ i ∈ t \ T₀, ‖s i‖ < δ ^ (t \ T₀).card :=
        prod_lt_pow_card_of_lt hne' fun i hi => ⟨norm_nonneg _, by
          have := (mem_sdiff.1 hi).2; rw [hT] at this; exact not_le.1 this⟩
    _ = ∏ i ∈ T₀ \ t, δ := by rw [prod_const, hcard]
    _ ≤ ∏ i ∈ T₀ \ t, ‖s i‖ :=
        Finset.prod_le_prod₀ (fun _ _ => hδ.le) fun i hi => (hT i).1 (mem_sdiff.1 hi).1

theorem exists_norm_coeff_zero_lt_norm_coeff_mul_pow (s : ι → Ω) {δ : ℝ} (hδ : 0 < δ) (h : ∃ i, ‖s i‖ < δ) :
    ∃ k, 0 < k ∧ k ≤ Fintype.card ι ∧ ‖(∏ i, (X + Polynomial.C (s i))).coeff 0‖ <
      ‖(∏ i, (X + Polynomial.C (s i))).coeff k‖ * δ ^ k := by
  classical
  set S := univ.filter fun i => ‖s i‖ < δ
  set T₀ := Sᶜ
  have hT : ∀ i, i ∈ T₀ ↔ δ ≤ ‖s i‖ := fun i => by simp [T₀, S]
  obtain ⟨i₀, hi₀⟩ := h
  have hS : S.Nonempty := ⟨i₀, by simp [S, hi₀]⟩
  have hk : S.card ≤ Fintype.card ι := card_le_univ S
  refine ⟨S.card, hS.card_pos, hk, ?_⟩
  have hT0 : T₀.card = Fintype.card ι - S.card := card_compl S
  have hqT : 0 < ∏ i ∈ T₀, ‖s i‖ := prod_pos fun i hi => lt_of_lt_of_le hδ ((hT i).1 hi)
  have hmem : T₀ ∈ (univ : Finset ι).powersetCard (Fintype.card ι - S.card) := by
    rw [mem_powersetCard]; exact ⟨subset_univ _, hT0⟩
  have hrest : ‖∑ t ∈ ((univ : Finset ι).powersetCard (Fintype.card ι - S.card)).erase T₀,
      ∏ i ∈ t, s i‖ < ∏ i ∈ T₀, ‖s i‖ := by
    rcases (((univ : Finset ι).powersetCard (Fintype.card ι - S.card)).erase T₀).eq_empty_or_nonempty
      with he | hne
    · rw [he, sum_empty, norm_zero]; exact hqT
    · obtain ⟨t, ht, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne
        (fun t => ∏ i ∈ t, s i)
      refine lt_of_le_of_lt hle ?_
      rw [norm_prod]
      obtain ⟨htT, htP⟩ := mem_erase.1 ht
      rw [mem_powersetCard] at htP
      exact prod_norm_lt_of_card_eq_of_ne s hδ hT (htP.2.trans hT0.symm) htT
  have hck : ‖(∏ i, (X + Polynomial.C (s i))).coeff S.card‖ = ∏ i ∈ T₀, ‖s i‖ := by
    rw [coeff_prod_X_add_C_eq_sum_powersetCard s hk, ← add_sum_erase _ _ hmem]
    have hn : ‖∏ i ∈ T₀, s i‖ = ∏ i ∈ T₀, ‖s i‖ := norm_prod _ _
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
      (by rw [hn]; exact (ne_of_lt hrest).symm), hn]
    exact max_eq_left hrest.le
  rw [hck, norm_coeff_zero_prod_X_add_C, ← prod_mul_prod_compl S, mul_comm]
  refine mul_lt_mul_of_pos_left ?_ hqT
  exact prod_lt_pow_card_of_lt hS fun i hi => ⟨norm_nonneg _, by simpa [S] using hi⟩

end
end Desingularization.SemistableReduction.AlgClosedValuedFields.OpenFiniteFibers
