import Desingularization.SemistableReduction.AbhyankarInequality.LocalMonomializationProperties
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.ImmediateExtensions.SumOfDistinctValues
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

lemma ne_zero_of_mem {κ : IntermediateField k Ω} {T : Set Ω} (hT : IsTermSystem w κ T) {t : Ω}
    (ht : t ∈ T) : t ≠ 0 := fun h => hT.2.1 (h ▸ ht)

lemma valuation_pos {x : Ω} (hx : x ≠ 0) : 0 < w x := pos_iff_ne_zero.2 ((w.ne_zero_iff).2 hx)

lemma div_mem_of_valuation_eq {κ : IntermediateField k Ω} {T : Set Ω} (hT : IsTermSystem w κ T)
    {s t : Ω} (hs : s ∈ T) (ht : t ∈ T) (h : w s = w t) : s / t ∈ κ := by
  have ht0 := ne_zero_of_mem hT ht
  have hm : s * t⁻¹ ∈ T := hT.2.2.1 s hs _ (hT.2.2.2.1 t ht)
  have h1 : w (s * t⁻¹) = 1 := by
    rw [map_mul, map_inv₀, h, mul_inv_cancel₀ ((w.ne_zero_iff).2 ht0)]
  rw [div_eq_mul_inv]; exact hT.2.2.2.2 _ hm h1

lemma valuation_eq_of_valuation_sub_lt {a t : Ω} (h : w (a - t) < w a) : w t = w a :=
  Valuation.map_eq_of_sub_lt w (by rw [Valuation.map_sub_swap]; exact h)

lemma exists_eq_or_exists_term_approx_of_hasLeadingTerms {κ L : IntermediateField k Ω} {T₀ T : Set Ω} (hT : IsTermSystem w κ T)
    (hsub : T₀ ⊆ T) (hL : T₀ ⊆ (L : Set Ω)) (hlead : HasLeadingTerms w T₀ L) :
    ∀ (n : ℕ) (S : Finset Ω), S.card ≤ n → (↑S : Set Ω) ⊆ T → ∀ (f : Ω → Ω), (∀ x ∈ S, f x ∈ L) →
      ∀ l' ∈ L, ∃ l ∈ L, l' + ∑ x ∈ S, f x * x = l ∨
        ∃ t ∈ T, t ∉ T₀ ∧ w (l' + ∑ x ∈ S, f x * x - l - t) < w t := by
  classical
  intro n
  induction n with
  | zero =>
    intro S hS _ f _ l' hl'
    refine ⟨l', hl', Or.inl ?_⟩
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hS)]; simp
  | succ n ih =>
    intro S hS hST f hf l' hl'
    by_cases hz : ∀ x ∈ S, f x = 0
    · refine ⟨l', hl', Or.inl ?_⟩
      rw [Finset.sum_eq_zero (fun x hx => by rw [hz x hx, zero_mul]), add_zero]
    push Not at hz
    obtain ⟨x₁, hx₁S, hfx₁⟩ := hz
    obtain ⟨xs, hxsS, hmax⟩ := S.exists_max_image (fun x => w (f x * x)) ⟨x₁, hx₁S⟩
    have hx0 : ∀ x ∈ S, x ≠ 0 := fun x hx => ne_zero_of_mem hT (hST hx)
    set M := w (f xs * xs) with hM
    have hMpos : 0 < M := lt_of_lt_of_le (valuation_pos (mul_ne_zero hfx₁ (hx0 x₁ hx₁S))) (hmax x₁ hx₁S)
    have hPf : ∀ x ∈ S, w (f x * x) = M → f x ≠ 0 := by
      intro x _ hP h0; rw [h0, zero_mul, map_zero] at hP; exact hMpos.ne' hP.symm
    have hu : ∀ x ∈ S, w (f x * x) = M → ∃ u ∈ T₀, w (f x - u) < w (f x) :=
      fun x hx hP => hlead _ (hf x hx) (hPf x hx hP)
    choose! u huT huw using hu
    have hfs : f xs ≠ 0 := hPf xs hxsS rfl
    have hus : u xs ∈ T₀ := huT xs hxsS rfl
    have hus0 : u xs ≠ 0 := ne_zero_of_mem hT (hsub hus)
    have huval : ∀ x ∈ S, w (f x * x) = M → w (u x * x) = M := by
      intro x hx hP; rw [map_mul, valuation_eq_of_valuation_sub_lt (huw x hx hP), ← map_mul, hP]
    set e : Ω → Ω := fun x => if w (f x * x) = M then u x * x else 0 with he
    set σ := ∑ x ∈ S, e x with hσ
    by_cases hσL : σ ∈ L
    · set g : Ω → Ω := fun x => if w (f x * x) = M then f x - f xs * u x / u xs else f x with hg
      have hgx : ∀ x, g x * x = f x * x - f xs / u xs * e x := by
        intro x; simp only [hg, he]; split_ifs <;> field_simp <;> ring
      have hid : l' + ∑ x ∈ S, f x * x = (l' + f xs * σ / u xs) + ∑ x ∈ S.erase xs, g x * x := by
        have h1 := (Finset.add_sum_erase S (fun x => f x * x) hxsS).symm
        have h2 : σ = e xs + ∑ x ∈ S.erase xs, e x := (Finset.add_sum_erase S e hxsS).symm
        have h3 : e xs = u xs * xs := by simp only [he]; exact if_pos hM.symm
        rw [h1, h2, h3]
        simp only [hgx, Finset.sum_sub_distrib, ← Finset.mul_sum]
        field_simp; ring
      have hgL : ∀ x ∈ S.erase xs, g x ∈ L := by
        intro x hx
        have hxS := Finset.mem_of_mem_erase hx
        simp only [hg]; split_ifs with hP
        · exact L.sub_mem (hf x hxS) (L.div_mem (L.mul_mem (hf xs hxsS) (hL (huT x hxS hP))) (hL hus))
        · exact hf x hxS
      have hl'' : l' + f xs * σ / u xs ∈ L :=
        L.add_mem hl' (L.div_mem (L.mul_mem (hf xs hxsS) hσL) (hL hus))
      have hcard : (S.erase xs).card ≤ n := by
        rw [Finset.card_erase_of_mem hxsS]; omega
      obtain ⟨l, hl, hres⟩ := ih (S.erase xs) hcard
        (fun x hx => hST (Finset.mem_of_mem_erase hx)) g hgL _ hl''
      exact ⟨l, hl, by rw [hid]; exact hres⟩
    · have hσ0 : σ ≠ 0 := fun h => hσL (h ▸ L.zero_mem)
      have hts : u xs * xs ∈ T := hT.2.2.1 _ (hsub hus) _ (hST hxsS)
      have hts0 : u xs * xs ≠ 0 := mul_ne_zero hus0 (hx0 xs hxsS)
      set c := ∑ x ∈ S, e x / (u xs * xs) with hc
      have hcκ : c ∈ κ := by
        refine IntermediateField.sum_mem κ (fun x hx => ?_)
        simp only [he]; split_ifs with hP
        · exact div_mem_of_valuation_eq hT (hT.2.2.1 _ (hsub (huT x hx hP)) _ (hST hx)) hts
            (by rw [huval x hx hP, huval xs hxsS rfl])
        · rw [zero_div]; exact κ.zero_mem
      have hσc : σ = u xs * xs * c := by
        rw [hc, Finset.mul_sum]; refine Finset.sum_congr rfl (fun x _ => ?_); rw [mul_div_cancel₀ _ hts0]
      have hc0 : c ≠ 0 := fun h => hσ0 (by rw [hσc, h, mul_zero])
      have hcT := hT.1 c hcκ hc0
      have hσT : σ ∈ T := hσc ▸ hT.2.2.1 _ hts _ hcT.2
      have hσw : w σ = M := by rw [hσc, map_mul, hcT.1, mul_one, huval xs hxsS rfl]
      refine ⟨l', hl', Or.inr ⟨σ, hσT, fun h => hσL (hL h), ?_⟩⟩
      have hdiff : l' + ∑ x ∈ S, f x * x - l' - σ = ∑ x ∈ S, (f x * x - e x) := by
        rw [hσ, Finset.sum_sub_distrib]; ring
      rw [hdiff, hσw]
      refine Valuation.map_sum_lt w hMpos.ne' (fun x hx => ?_)
      simp only [he]; split_ifs with hP
      · rw [← sub_mul, map_mul, ← hP, map_mul]
        exact mul_lt_mul_of_pos_right (huw x hx hP) (valuation_pos (hx0 x hx))
      · rw [sub_zero]; exact lt_of_le_of_ne (hmax x hx) hP

end Desingularization.SemistableReduction.ImmediateExtensions.SumOfDistinctValues
