import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.AbhyankarInequality.TermOfValue
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.ImmediateExtensions.FrobeniusImageTermSystem
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
variable {p : ℕ} [Fact p.Prime] [CharP Ω p]

section
variable [Desingularization.PerfectBaseField k]

variable (p) in
def frobeniusImage (K : IntermediateField k Ω) : IntermediateField k Ω :=
  (K.toSubfield.map (frobenius Ω p)).toIntermediateField (fun c => by
    have : CharP k p := (Algebra.charP_iff k Ω p).2 inferInstance
    obtain ⟨d, hd⟩ := Desingularization.PerfectBaseField.exists_pow_prime_pow_eq k p 1 c
    rw [pow_one] at hd
    exact ⟨algebraMap k Ω d, K.algebraMap_mem d, by rw [frobenius_def, ← map_pow, hd]⟩)

theorem mem_frobeniusImage {K : IntermediateField k Ω} {a : Ω} : a ∈ frobeniusImage p K ↔ ∃ b ∈ K, b ^ p = a := by
  show a ∈ K.toSubfield.map (frobenius Ω p) ↔ _
  rw [Subfield.mem_map]; simp [frobenius_def]

theorem pow_mem_frobeniusImage {K : IntermediateField k Ω} {b : Ω} (hb : b ∈ K) : b ^ p ∈ frobeniusImage p K :=
  mem_frobeniusImage.2 ⟨b, hb, rfl⟩

end

variable (p) in
def pPowSet (T : Set Ω) : Set Ω := {s | ∃ t ∈ T, t ^ p = s}

theorem isTermSystem_monomialTerms {κ₀ : IntermediateField k Ω} {r : ℕ} {x : Fin r → Ω} (hx : Desingularization.MultiplicativelyIndependentValues w x)
    (hκ : ∀ c ∈ κ₀, c ≠ 0 → w c = 1) : IsTermSystem w κ₀ (monomialTerms κ₀ x) := by
  obtain ⟨hx0, hxi⟩ := hx
  have hP : ∀ a : Fin r → ℤ, (∏ i, x i ^ a i) ≠ 0 :=
    fun a => Finset.prod_ne_zero_iff.2 (fun i _ => zpow_ne_zero _ (hx0 i))
  refine ⟨fun c hc hc0 => ⟨hκ c hc hc0, c, hc, hc0, 0, by simp⟩, ?_, ?_, ?_, ?_⟩
  · rintro ⟨c, hc, hc0, a, h⟩; exact mul_ne_zero hc0 (hP a) h.symm
  · rintro s ⟨c, hc, hc0, a, rfl⟩ t ⟨c', hc', hc0', a', rfl⟩
    refine ⟨c * c', mul_mem hc hc', mul_ne_zero hc0 hc0', a + a', ?_⟩
    simp only [Pi.add_apply]
    rw [Finset.prod_congr rfl (fun i _ => zpow_add₀ (hx0 i) _ _), Finset.prod_mul_distrib]; ring
  · rintro s ⟨c, hc, hc0, a, rfl⟩
    refine ⟨c⁻¹, inv_mem hc, inv_ne_zero hc0, -a, ?_⟩
    simp only [Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib, mul_inv]
  · rintro s ⟨c, hc, hc0, a, rfl⟩ h1
    have : a = 0 := by
      apply hxi
      rw [map_mul, hκ c hc hc0, one_mul, map_prod] at h1
      simpa only [map_zpow₀] using h1
    subst this; simpa using hc

theorem monomialTerms_subset {κ₀ : IntermediateField k Ω} {r : ℕ} {x : Fin r → Ω} (K : IntermediateField k Ω)
    (hκK : κ₀ ≤ K) (hxK : ∀ i, x i ∈ K) : monomialTerms κ₀ x ⊆ K := by
  rintro t ⟨c, hc, -, a, rfl⟩
  exact mul_mem (hκK hc) (prod_mem fun i _ => zpow_mem (hxK i) _)

theorem mem_monomialTerms {κ₀ : IntermediateField k Ω} {r : ℕ} {x : Fin r → Ω} (i : Fin r) :
    x i ∈ monomialTerms κ₀ x :=
  ⟨1, one_mem _, one_ne_zero, Pi.single i 1, by
    rw [one_mul, Finset.prod_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zpow_zero])
      (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same, zpow_one]⟩

theorem isTermSystem_pPowSet [Desingularization.PerfectBaseField k] {κ : IntermediateField k Ω} {T : Set Ω} (hT : IsTermSystem w κ T) :
    IsTermSystem w (frobeniusImage p κ) (pPowSet p T) := by
  obtain ⟨h1, h0, hmul, hinv, hk⟩ := hT
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c hc hc0
    obtain ⟨d, hd, rfl⟩ := mem_frobeniusImage.1 hc
    have hd0 : d ≠ 0 := fun h => hc0 (by rw [h, zero_pow hp0])
    obtain ⟨hw1, hdT⟩ := h1 d hd hd0
    exact ⟨by rw [map_pow, hw1, one_pow], d, hdT, rfl⟩
  · rintro ⟨t, ht, h⟩; exact h0 (((pow_eq_zero_iff hp0).1 h) ▸ ht)
  · rintro s ⟨t, ht, rfl⟩ s' ⟨t', ht', rfl⟩; exact ⟨t * t', hmul _ ht _ ht', mul_pow _ _ _⟩
  · rintro s ⟨t, ht, rfl⟩; exact ⟨t⁻¹, hinv _ ht, inv_pow _ _⟩
  · rintro s ⟨t, ht, rfl⟩ h
    rw [map_pow] at h
    have : w t = 1 := (pow_left_inj₀ zero_le zero_le hp0).1 (by rw [h, one_pow])
    exact pow_mem_frobeniusImage (hk t ht this)

theorem hasLeadingTerms_pPowSet [Desingularization.PerfectBaseField k] {T : Set Ω} {F L : IntermediateField k Ω} (hFL : F ≤ L)
    (hL : HasLeadingTerms w T L) : HasLeadingTerms w (pPowSet p T) (frobeniusImage p F) := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  intro a ha ha0
  obtain ⟨f, hf, rfl⟩ := mem_frobeniusImage.1 ha
  have hf0 : f ≠ 0 := fun h => ha0 (by rw [h, zero_pow hp0])
  obtain ⟨t, ht, hft⟩ := hL f (hFL hf) hf0
  refine ⟨t ^ p, ⟨t, ht, rfl⟩, ?_⟩
  rw [← sub_pow_char, map_pow, map_pow]; exact pow_lt_pow_left₀ hft zero_le hp0

end Desingularization.SemistableReduction.ImmediateExtensions.FrobeniusImageTermSystem
