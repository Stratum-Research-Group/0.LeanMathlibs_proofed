import Desingularization.LogResolution.AbhyankarInequality.MonomialTermSystem
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization.PrimeToPRoots
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
variable {κ₀ : IntermediateField k Ω} {p : ℕ} [hpf : Fact p.Prime] [CharP k p] {r : ℕ} {x : Fin r → Ω}

theorem valuation_sub_lt_of_lt {a s : Ω} (h : w (a - s) < w s) : w (a - s) < w a := by
  rwa [Valuation.map_eq_of_sub_lt w h]

variable {F L : IntermediateField k Ω}

theorem exists_valuation_sub_lt_of_mem_sup_adjoin (hκ₀ : ∀ c ∈ κ₀, c ≠ 0 → w c = 1) (hx : Desingularization.MultiplicativelyIndependentValues w x) (hFL : F ≤ L)
    (hT₀F : monomialTerms κ₀ x ⊆ F) (hLead : HasLeadingTerms w (monomialTerms κ₀ x) L) (hTA : TermSpanBestApproximation k Ω w)
    (hint : ∀ t ∈ primeToPRootsOfTerms κ₀ p x, IsIntegral F t) :
    ∀ a ∈ L ⊔ adjoin k (primeToPRootsOfTerms κ₀ p x), a ≠ 0 → ∃ s ∈ primeToPRootsOfTerms κ₀ p x, w (a - s) < w a := by
  intro a ha ha0
  have hIT := isTermSystem_primeToPRootsOfTerms (p := p) hκ₀ hx
  have hIT₀ := isTermSystem_monomialTerms hκ₀ hx
  have hsub : monomialTerms κ₀ x ⊆ primeToPRootsOfTerms κ₀ p x := monomialTerms_subset_primeToPRootsOfTerms hpf.out.ne_one
  have hspan := mem_span_of_mem_sup_adjoin (L' := L) one_mem_primeToPRootsOfTerms (fun s hs t ht => mul_mem_primeToPRootsOfTerms hpf.out hx.1 hs ht)
    (fun t ht => SeparableClosureField.isIntegral_of_le hFL (hint t ht)) ha
  obtain ⟨l, hl, hcase⟩ := hTA κ₀ (separableClosureRestrictScalars κ₀) L (monomialTerms κ₀ x) (primeToPRootsOfTerms κ₀ p x) hIT₀ hIT hsub
    (fun t ht => hFL (hT₀F ht)) hLead a hspan
  rcases hcase with rfl | ⟨t, ht, htn, hlt⟩
  · obtain ⟨t₀, ht₀, h⟩ := hLead a hl ha0
    exact ⟨t₀, hsub ht₀, h⟩
  by_cases hl0 : l = 0
  · subst hl0; rw [sub_zero] at hlt; exact ⟨t, ht, valuation_sub_lt_of_lt hlt⟩
  obtain ⟨t₀, ht₀, hl₀⟩ := hLead l hl hl0
  have hwt₀ : w t₀ = w l := Valuation.map_eq_of_sub_lt w (by rwa [Valuation.map_sub_swap])
  have hl₀' : w (l - t₀) < w t₀ := by rwa [hwt₀]
  rcases lt_trichotomy (w t) (w t₀) with h | h | h
  · refine ⟨t₀, hsub ht₀, valuation_sub_lt_of_lt ?_⟩
    have e : a - t₀ = (l - t₀) + ((a - l - t) + t) := by ring
    rw [e]; exact w.map_add_lt hl₀' (w.map_add_lt (hlt.trans h) h)
  · have ht₀0 : t₀ ≠ 0 := fun h0 => hIT₀.2.1 (h0 ▸ ht₀)
    have hne : t₀ + t ≠ 0 := by
      intro h0
      have : t = -t₀ := by linear_combination h0
      exact htn (this ▸ neg_mem_monomialTerms ht₀)
    have hu : t * t₀⁻¹ ∈ primeToPRootsOfTerms κ₀ p x := mul_mem_primeToPRootsOfTerms hpf.out hx.1 ht (inv_mem_primeToPRootsOfTerms (hsub ht₀))
    have hwu : w (t * t₀⁻¹) = 1 := by
      rw [map_mul, map_inv₀, h, mul_inv_cancel₀ ((Valuation.ne_zero_iff w).2 ht₀0)]
    have hu' := mem_separableClosureRestrictScalars_of_valuation_eq_one hκ₀ hx hu hwu
    have h1u : 1 + t * t₀⁻¹ ∈ separableClosureRestrictScalars κ₀ := add_mem (one_mem _) hu'
    have he : t₀ * (1 + t * t₀⁻¹) = t₀ + t := by field_simp
    have h1u0 : 1 + t * t₀⁻¹ ≠ 0 := fun h0 => hne (by rw [← he, h0, mul_zero])
    have hs : t₀ + t ∈ primeToPRootsOfTerms κ₀ p x := he ▸ mul_mem_primeToPRootsOfTerms hpf.out hx.1 (hsub ht₀) (mem_primeToPRootsOfTerms_of_mem_separableClosure hpf.out.ne_one h1u h1u0)
    have hws : w (t₀ + t) = w t₀ := by rw [← he, map_mul, valuation_eq_one_of_mem_separableClosureRestrictScalars hκ₀ _ h1u h1u0, mul_one]
    refine ⟨t₀ + t, hs, valuation_sub_lt_of_lt ?_⟩
    have e : a - (t₀ + t) = (l - t₀) + (a - l - t) := by ring
    rw [e, hws]; exact w.map_add_lt hl₀' (h ▸ hlt)
  · refine ⟨t, ht, valuation_sub_lt_of_lt ?_⟩
    have e : a - t = (l - t₀) + (t₀ + (a - l - t)) := by ring
    rw [e]; exact w.map_add_lt (hl₀'.trans h) (w.map_add_lt h hlt)

theorem mem_of_mem_sup_adjoin (hκ₀ : ∀ c ∈ κ₀, c ≠ 0 → w c = 1) (hx : Desingularization.MultiplicativelyIndependentValues w x) (hFL : F ≤ L)
    (hT₀F : monomialTerms κ₀ x ⊆ F) (hLead : HasLeadingTerms w (monomialTerms κ₀ x) L) (hTA : TermSpanBestApproximation k Ω w)
    (hint : ∀ t ∈ primeToPRootsOfTerms κ₀ p x, IsIntegral F t) {a : Ω} (haL : a ∈ L)
    (haE : a ∈ F ⊔ adjoin k (primeToPRootsOfTerms κ₀ p x)) : a ∈ F := by
  have hIT := isTermSystem_primeToPRootsOfTerms (p := p) hκ₀ hx
  have hIT₀ := isTermSystem_monomialTerms hκ₀ hx
  have hsub : monomialTerms κ₀ x ⊆ primeToPRootsOfTerms κ₀ p x := monomialTerms_subset_primeToPRootsOfTerms hpf.out.ne_one
  have hspan := mem_span_of_mem_sup_adjoin (L' := F) one_mem_primeToPRootsOfTerms (fun s hs t ht => mul_mem_primeToPRootsOfTerms hpf.out hx.1 hs ht) hint haE
  have hLeadF : HasLeadingTerms w (monomialTerms κ₀ x) F := fun b hb hb0 => hLead b (hFL hb) hb0
  obtain ⟨f, hf, hcase⟩ := hTA κ₀ (separableClosureRestrictScalars κ₀) F _ _ hIT₀ hIT hsub hT₀F hLeadF a hspan
  rcases hcase with rfl | ⟨t, ht, htn, hlt⟩
  · exact hf
  exfalso
  have hb : a - f ∈ L := sub_mem haL (hFL hf)
  have hb0 : a - f ≠ 0 := by
    intro h0; rw [h0, zero_sub, Valuation.map_neg] at hlt; exact lt_irrefl _ hlt
  obtain ⟨t₀, ht₀, h₀⟩ := hLead _ hb hb0
  have hwt : w (a - f) = w t := Valuation.map_eq_of_sub_lt w hlt
  rw [hwt] at h₀
  have hd : w (t₀ - t) < w t := by
    have e : t₀ - t = (a - f - t) - (a - f - t₀) := by ring
    rw [e]; exact (w.map_sub _ _).trans_lt (max_lt hlt h₀)
  have ht0 : t ≠ 0 := ne_zero_of_mem_primeToPRootsOfTerms hx.1 ht
  have hu : t₀ * t⁻¹ ∈ primeToPRootsOfTerms κ₀ p x := mul_mem_primeToPRootsOfTerms hpf.out hx.1 (hsub ht₀) (inv_mem_primeToPRootsOfTerms ht)
  have e2 : (t₀ * t⁻¹ - 1) * t = t₀ - t := by field_simp
  have hlt1 : w (t₀ * t⁻¹ - 1) < 1 := by
    have : w (t₀ * t⁻¹ - 1) * w t < 1 * w t := by rw [← map_mul, one_mul, e2]; exact hd
    exact lt_of_mul_lt_mul_right this zero_le
  have hwu : w (t₀ * t⁻¹) = 1 := by
    have := Valuation.map_eq_of_sub_lt w (x := (1 : Ω)) (y := t₀ * t⁻¹) (by rwa [map_one])
    rwa [map_one] at this
  have hu' := mem_separableClosureRestrictScalars_of_valuation_eq_one hκ₀ hx hu hwu
  have hm : t₀ * t⁻¹ - 1 ∈ separableClosureRestrictScalars κ₀ := sub_mem hu' (one_mem _)
  have hz : t₀ * t⁻¹ - 1 = 0 := by
    by_contra hz
    exact (lt_irrefl (1 : ℝ≥0)) (valuation_eq_one_of_mem_separableClosureRestrictScalars hκ₀ _ hm hz ▸ hlt1)
  have : t₀ = t := by
    have := e2; rw [hz, zero_mul] at this; exact (sub_eq_zero.1 this.symm)
  exact htn (this ▸ ht₀)

end Desingularization.LogResolution.Henselization.PrimeToPRoots
