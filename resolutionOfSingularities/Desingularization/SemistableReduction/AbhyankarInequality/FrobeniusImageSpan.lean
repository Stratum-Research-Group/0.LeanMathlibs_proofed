import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.AbhyankarInequality.FrobeniusImage
import Desingularization.SemistableReduction.AbhyankarInequality.Henselization
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.ImmediateExtensions.FrobeniusImageTermSystem
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
variable {p : ℕ} [Fact p.Prime] [CharP Ω p] [Desingularization.PerfectBaseField k]

section
variable {F : IntermediateField k Ω} {T : Set Ω}

theorem mul_mem_span (hmul : ∀ s ∈ T, ∀ t ∈ T, s * t ∈ T) {a b : Ω}
    (ha : a ∈ Submodule.span (frobeniusImage p F) T) (hb : b ∈ Submodule.span (frobeniusImage p F) T) :
    a * b ∈ Submodule.span (frobeniusImage p F) T := by
  induction ha using Submodule.span_induction with
  | mem s hs =>
    induction hb using Submodule.span_induction with
    | mem t ht => exact Submodule.subset_span (hmul s hs t ht)
    | zero => rw [mul_zero]; exact zero_mem _
    | add b c _ _ hb hc => rw [mul_add]; exact add_mem hb hc
    | smul c b _ hb => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hb
  | zero => rw [zero_mul]; exact zero_mem _
  | add a c _ _ ha hc => rw [add_mul]; exact add_mem ha hc
  | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha

theorem pow_mem_frobeniusImage_of_mem_span (hSubsetField : T ⊆ F) {a : Ω} (ha : a ∈ Submodule.span (frobeniusImage p F) T) :
    a ^ p ∈ frobeniusImage p F := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  induction ha using Submodule.span_induction with
  | mem t ht => exact pow_mem_frobeniusImage (hSubsetField ht)
  | zero => rw [zero_pow hp0]; exact zero_mem _
  | add a b _ _ ha hb => rw [add_pow_char]; exact add_mem ha hb
  | smul c a _ ha =>
    rw [Algebra.smul_def, mul_pow]
    exact mul_mem (pow_mem c.2 p) ha

theorem mem_span_of_mem_frobeniusImage (h1 : (1 : Ω) ∈ T) {b : Ω} (hb : b ∈ frobeniusImage p F) :
    b ∈ Submodule.span (frobeniusImage p F) T := by
  have := Submodule.smul_mem (Submodule.span (frobeniusImage p F) T) (⟨b, hb⟩ : frobeniusImage p F)
    (Submodule.subset_span h1)
  rw [Algebra.smul_def, mul_one] at this
  exact this

theorem pow_mem_span (h1 : (1 : Ω) ∈ T) (hmul : ∀ s ∈ T, ∀ t ∈ T, s * t ∈ T) {a : Ω}
    (ha : a ∈ Submodule.span (frobeniusImage p F) T) (n : ℕ) : a ^ n ∈ Submodule.span (frobeniusImage p F) T := by
  induction n with
  | zero => rw [pow_zero]; exact Submodule.subset_span h1
  | succ n ih => rw [pow_succ]; exact mul_mem_span hmul ih ha

variable (p F T) in
def spanOverFrobeniusImage (h1 : (1 : Ω) ∈ T) (hmul : ∀ s ∈ T, ∀ t ∈ T, s * t ∈ T) (hSubsetField : T ⊆ F)
    (halg : ∀ c : k, algebraMap k Ω c ∈ Submodule.span (frobeniusImage p F) T) : IntermediateField k Ω where
  carrier := Submodule.span (frobeniusImage p F) T
  mul_mem' ha hb := mul_mem_span hmul ha hb
  one_mem' := Submodule.subset_span h1
  add_mem' ha hb := add_mem ha hb
  zero_mem' := zero_mem _
  algebraMap_mem' := halg
  inv_mem' a ha := by
    have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
    by_cases ha0 : a = 0
    · rw [ha0, inv_zero]; exact zero_mem _
    have e : a⁻¹ = (a ^ p)⁻¹ * a ^ (p - 1) := by
      rw [← pow_sub_one_mul hp0 a]; field_simp
    rw [e]
    exact mul_mem_span hmul (mem_span_of_mem_frobeniusImage h1 (inv_mem (pow_mem_frobeniusImage_of_mem_span hSubsetField ha)))
      (pow_mem_span h1 hmul ha _)

end

theorem noImmediatePurelyInseparableExt_of_bestApproxInTermSpan (hTA : BestApproxInTermSpan k Ω w) : NoImmediatePurelyInseparableExt k Ω w p := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  intro κ₀ F L r x hx hκ hF hFL hLead z hz hzp
  set F₀ : IntermediateField k Ω := κ₀ ⊔ adjoin k (Set.range x) with hF₀
  have hT₀ : IsTermSystem w κ₀ (monomialTerms κ₀ x) := isTermSystem_monomialTerms hx hκ
  have hT₀F₀ : monomialTerms κ₀ x ⊆ F₀ :=
    monomialTerms_subset F₀ le_sup_left (fun i => le_sup_right (a := κ₀) (subset_adjoin k _ ⟨i, rfl⟩))
  have hF₀F : ∀ a ∈ F₀, a ∈ F := fun a ha => by
    rw [← SetLike.mem_coe, hF]; exact HenselizationClosureDistance.self_subset_henselization w F₀ ha
  have hT₀F : monomialTerms κ₀ x ⊆ F := fun t ht => hF₀F t (hT₀F₀ ht)
  have halg : ∀ c : k, algebraMap k Ω c ∈ Submodule.span (frobeniusImage p F) (monomialTerms κ₀ x) := by
    intro c
    by_cases hc : algebraMap k Ω c = 0
    · rw [hc]; exact zero_mem _
    · exact Submodule.subset_span (hT₀.1 _ (κ₀.algebraMap_mem c) hc).2
  set S := spanOverFrobeniusImage p F (monomialTerms κ₀ x) (one_mem_of_isTermSystem hT₀) hT₀.2.2.1 hT₀F halg with hS
  have hmemS : ∀ a, a ∈ S ↔ a ∈ Submodule.span (frobeniusImage p F) (monomialTerms κ₀ x) := fun a => Iff.rfl
  have hF₀S : F₀ ≤ S := by
    refine sup_le (fun c hc => ?_) (adjoin_le_iff.2 ?_)
    · rw [hmemS]
      by_cases hc0 : c = 0
      · rw [hc0]; exact zero_mem _
      · exact Submodule.subset_span (hT₀.1 c hc hc0).2
    · rintro _ ⟨i, rfl⟩; exact (hmemS _).2 (Submodule.subset_span (mem_monomialTerms i))
  have hFS : ∀ a ∈ F, a ∈ S := by
    intro a ha
    have ha' : a ∈ Desingularization.henselization w F₀ := by rw [← hF]; exact ha
    have hsep : IsSeparable F₀ a := ha'.1
    have hap : a ^ p ∈ S := (hmemS _).2 (mem_span_of_mem_frobeniusImage (one_mem_of_isTermSystem hT₀) (pow_mem_frobeniusImage ha))
    have e := IntermediateField.adjoin_simple_eq_adjoin_pow_expChar_of_isSeparable F₀ Ω hsep p
    have h1 : a ∈ (IntermediateField.adjoin F₀ ({a} : Set Ω)) :=
      IntermediateField.mem_adjoin_simple_self F₀ a
    rw [e] at h1
    have h2 : a ∈ (IntermediateField.adjoin F₀ ({a ^ p} : Set Ω)).restrictScalars k :=
      (IntermediateField.mem_restrictScalars k).2 h1
    rw [IntermediateField.restrictScalars_adjoin] at h2
    exact (IntermediateField.adjoin_le_iff.2 (Set.union_subset (fun b hb => hF₀S hb)
      (Set.singleton_subset_iff.2 hap))) h2
  have hzS : z ^ p ∈ Submodule.span (frobeniusImage p F) (monomialTerms κ₀ x) := (hmemS _).1 (hFS _ hzp)
  have hpsub : pPowSet p (monomialTerms κ₀ x) ⊆ monomialTerms κ₀ x := by
    rintro _ ⟨t, ht, rfl⟩; exact pow_mem_of_isTermSystem hT₀ ht p
  have hpsubF : pPowSet p (monomialTerms κ₀ x) ⊆ (frobeniusImage p F : Set Ω) := by
    rintro _ ⟨t, ht, rfl⟩; exact pow_mem_frobeniusImage (hT₀F ht)
  obtain ⟨l, hl, h | ⟨t, ht, htn, hlt⟩⟩ := hTA (frobeniusImage p κ₀) κ₀ (frobeniusImage p F) (pPowSet p (monomialTerms κ₀ x))
    (monomialTerms κ₀ x) (isTermSystem_pPowSet hT₀) hT₀ hpsub hpsubF (hasLeadingTerms_pPowSet hFL hLead) (z ^ p) hzS
  · obtain ⟨f, hf, rfl⟩ := mem_frobeniusImage.1 hl
    have h0 : (z - f) ^ p = 0 := by rw [sub_pow_char, h, sub_self]
    rw [sub_eq_zero.1 ((pow_eq_zero_iff hp0).1 h0)]; exact hf
  · exfalso
    obtain ⟨f, hf, rfl⟩ := mem_frobeniusImage.1 hl
    have hd0 : z - f ≠ 0 := by
      intro h0
      have : z ^ p - f ^ p = 0 := by rw [← sub_pow_char, h0, zero_pow hp0]
      rw [this, zero_sub, Valuation.map_neg] at hlt; exact lt_irrefl _ hlt
    obtain ⟨t', ht', hdt⟩ := hLead (z - f) (sub_mem hz (hFL hf)) hd0
    have hwt : w (z ^ p - f ^ p) = w t := Valuation.map_eq_of_sub_lt w hlt
    have hpp : w ((z - f) ^ p - t' ^ p) < w ((z - f) ^ p) := by
      rw [← sub_pow_char, map_pow, map_pow]; exact pow_lt_pow_left₀ hdt zero_le hp0
    rw [sub_pow_char, hwt] at hpp
    have : t' ^ p = t := eq_of_isTermSystem_of_val_sub_lt hT₀ (pow_mem_of_isTermSystem hT₀ ht' p) ht (by
      have e : t' ^ p - t = (z ^ p - f ^ p - t) - (z ^ p - f ^ p - t' ^ p) := by ring
      rw [e]; exact Valuation.map_sub_lt w hlt hpp)
    exact htn ⟨t', ht', this⟩

end Desingularization.SemistableReduction.ImmediateExtensions.FrobeniusImageTermSystem
