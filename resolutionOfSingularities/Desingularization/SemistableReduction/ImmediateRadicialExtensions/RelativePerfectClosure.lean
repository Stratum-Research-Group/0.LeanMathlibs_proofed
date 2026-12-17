import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.MaximallyCompleteAlgClosed
import Desingularization.SemistableReduction.AbhyankarInequality.HenselizationImmediate
open scoped NNReal
open Polynomial

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields
namespace IsometryExtension

variable {k : Type u} [Field k] {P : Type u} [NormedField P] [Algebra k P]

lemma add_pow_char_pow {p : ℕ} [Fact p.Prime] [CharP P p] (x y : P) (n : ℕ) :
    (x + y) ^ p ^ n = x ^ p ^ n + y ^ p ^ n := by
  have := map_add (iterateFrobenius P p n) x y
  simpa [iterateFrobenius_def] using this

lemma sub_pow_char_pow {p : ℕ} [Fact p.Prime] [CharP P p] (x y : P) (n : ℕ) :
    (x - y) ^ p ^ n = x ^ p ^ n - y ^ p ^ n := by
  have := map_sub (iterateFrobenius P p n) x y
  simpa [iterateFrobenius_def] using this

lemma pow_char_pow_add_mem (M : IntermediateField k P) {p : ℕ} {x : P} {e : ℕ} (h : x ^ p ^ e ∈ M) (f : ℕ) :
    x ^ p ^ (e + f) ∈ M := by
  rw [pow_add, pow_mul]; exact pow_mem h _

def relPerfectClosure (M : IntermediateField k P) (p : ℕ) [Fact p.Prime] [CharP P p] : IntermediateField k P where
  carrier := {x | ∃ e : ℕ, x ^ p ^ e ∈ M}
  mul_mem' := by
    rintro x y ⟨e, he⟩ ⟨f, hf⟩
    refine ⟨e + f, ?_⟩
    rw [mul_pow]
    exact M.mul_mem (pow_char_pow_add_mem M he f) (by rw [Nat.add_comm]; exact pow_char_pow_add_mem M hf e)
  one_mem' := ⟨0, by simpa using M.one_mem⟩
  add_mem' := by
    rintro x y ⟨e, he⟩ ⟨f, hf⟩
    refine ⟨e + f, ?_⟩
    rw [add_pow_char_pow]
    exact M.add_mem (pow_char_pow_add_mem M he f) (by rw [Nat.add_comm]; exact pow_char_pow_add_mem M hf e)
  zero_mem' := ⟨0, by simpa using M.zero_mem⟩
  algebraMap_mem' r := ⟨0, by simpa using M.algebraMap_mem r⟩
  inv_mem' := by
    rintro x ⟨e, he⟩
    exact ⟨e, by rw [inv_pow]; exact M.inv_mem he⟩

end IsometryExtension

open Desingularization.SemistableReduction.AlgClosedValuedFields.IsometryExtension in
theorem almostInvariantNearPerfectClosure_of_isometryExtension {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hA1 : ∀ (Ω : Type u) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0),
      ImmediateExtensions.IsTrivialOnBase k Ω w → LocalMonomialization.FrobeniusApproxOfStableDiscs k Ω w p)
    (hU : IsometryExtensionProperty.{u}) : AlmostInvariantNearPerfectClosure k p := by
  intro P _ _ _ hBig M τ r r' hrr hyp
  haveI := hBig.ac
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  let w := NormedField.valuation (K := P)
  have hw : ImmediateExtensions.IsTrivialOnBase k P w := fun c hc =>
    NNReal.eq (by rw [valuation_eq_norm, NNReal.coe_one]; exact hBig.triv c hc)
  obtain ⟨s, hrs, hsr'⟩ := exists_between hrr
  obtain ⟨s', hss', hs'r'⟩ := exists_between hsr'
  obtain ⟨c, hcC, hTc⟩ := exists_mem_algebraicClosure_norm_sub_le hBig M τ r s hrs hyp
  have hs0 : 0 ≤ s := (norm_nonneg _).trans hTc
  let E₀ := relPerfectClosure M p
  let E := ImmediateExtensions.HenselizationClosureDistance.henselization w E₀
  have hG : LocalMonomialization.IsConjugateIsometric w E := ImmediateExtensions.henselizationIsConjugateIsometric_of_isTrivialOnBase (p := p) hw (ImmediateExtensions.henselizationIsImmediateIdempotent_of_isTrivialOnBase hw) E₀ E rfl
  have hME : M ≤ E := fun x hx =>
    ImmediateExtensions.HenselizationClosureDistance.self_subset_henselization w E₀ (show x ∈ E₀ from ⟨0, by simpa using hx⟩)
  have hcI : IsIntegral E c := by
    obtain ⟨f, hfm, hf⟩ := (mem_algebraicClosure_iff.1 hcC).isIntegral
    refine ⟨f.map (IntermediateField.inclusion hME : M →+* E), hfm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hf
  by_cases key : ∀ τ', aeval τ' (minpoly E c) = 0 → w (τ - τ') < LocalMonomialization.infDist w τ E
  · exfalso
    obtain ⟨j, hj, -, a, haE, ha⟩ := hA1 P w hw E τ c hG hcI key
    have hdpos : 0 < LocalMonomialization.infDist w τ E ^ p ^ j := lt_of_le_of_lt zero_le ha
    obtain ⟨a', ha'E₀, haa'⟩ := ((ImmediateExtensions.HenselizationClosureDistance.mem_henselization_iff w E₀).1 haE).2 _ hdpos
    have h1 : w (τ ^ p ^ j - a') < LocalMonomialization.infDist w τ E ^ p ^ j := by
      have := w.map_add (τ ^ p ^ j - a) (a - a')
      rw [sub_add_sub_cancel] at this
      exact lt_of_le_of_lt this (max_lt ha haa')
    obtain ⟨e, he⟩ := ha'E₀
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq a' (pow_pos (Fact.out : p.Prime).pos j)
    have hbE : b ∈ E := ImmediateExtensions.HenselizationClosureDistance.self_subset_henselization w E₀
      (show b ∈ E₀ from ⟨j + e, by rw [pow_add, pow_mul, hb]; exact he⟩)
    have h2 : w (τ - b) ^ p ^ j = w (τ ^ p ^ j - a') := by rw [← map_pow, Desingularization.SemistableReduction.AlgClosedValuedFields.IsometryExtension.sub_pow_char_pow, hb]
    have h3 : LocalMonomialization.infDist w τ E ≤ w (τ - b) := ImmediateExtensions.HenselizationClosureDistance.infDist_le_valuation_sub w τ E hbE
    have h4 := pow_le_pow_left₀ zero_le h3 (p ^ j)
    rw [h2] at h4
    exact absurd h1 (not_lt.2 h4)
  · push_neg at key
    obtain ⟨c', hc', hdc'⟩ := key
    obtain ⟨h, hh, hhc⟩ := exists_isIsometryFixing_apply_eq_of_minpoly hU hBig E hG c c' hcI hc'
    have h1 := hyp h ⟨hh.1, fun x hx => hh.2 x (hME hx)⟩
    have h2 : ‖h τ - c'‖ ≤ s := by rw [← hhc, ← map_sub, hh.1]; exact hTc
    have h3 : ‖τ - c'‖ ≤ s :=
      (norm_sub_le_max_norm_sub τ (h τ) c').trans (max_le (by rw [norm_sub_rev]; linarith) h2)
    have h4 : LocalMonomialization.infDist w τ E < s'.toNNReal := by
      refine lt_of_le_of_lt hdc' ?_
      rw [← NNReal.coe_lt_coe, valuation_eq_norm, Real.coe_toNNReal _ (by linarith)]
      linarith
    obtain ⟨e0, he0, he0'⟩ := ImmediateExtensions.HenselizationClosureDistance.exists_valuation_sub_lt_of_infDist_lt w τ E h4
    obtain ⟨a, haE₀, hea⟩ :=
      ((ImmediateExtensions.HenselizationClosureDistance.mem_henselization_iff w E₀).1 he0).2 _ (lt_of_le_of_lt zero_le he0')
    obtain ⟨e, he⟩ := haE₀
    refine ⟨a, e, he, ?_⟩
    have h5 : w (τ - a) < s'.toNNReal := by
      have := w.map_add (τ - e0) (e0 - a)
      rw [sub_add_sub_cancel] at this
      exact lt_of_le_of_lt this (max_lt he0' hea)
    have h6 := NNReal.coe_lt_coe.2 h5
    rw [valuation_eq_norm, Real.coe_toNNReal _ (by linarith)] at h6
    linarith

end Desingularization.SemistableReduction.AlgClosedValuedFields
