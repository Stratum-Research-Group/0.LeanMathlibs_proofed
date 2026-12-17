import Desingularization.LogResolution.FFiniteResolution.PBasis.ResiduePBasis.PIndependentExtension
open scoped NNReal

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange.CenterLocalizationPBasis
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.ResiduePIndependence

variable (p : ℕ) [hp : Fact p.Prime]

section
variable {K : Type*} [Field K] [CharP K p] (v : Valuation K ℝ≥0)

theorem exists_val_sub_lt_one_not_mem_span_pMonomial (N : ℕ) (hN : HasPDegree p K N) {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → K)
    (ht : IsPIndependent p t) (hcard : Fintype.card ι < N) (s π : K) (hπ0 : π ≠ 0) (hπ : v π < 1) :
    ∃ s' : K, v (s' - s) < 1 ∧ s' ∉ Submodule.span (frobeniusFieldRange p K) (Set.range (pMonomial p t)) := by
  classical
  let V := pMonomialSubfield p t
  have hV : ∀ x, x ∈ V ↔ x ∈ Submodule.span (frobeniusFieldRange p K) (Set.range (pMonomial p t)) := fun x => Iff.rfl
  have hpow : ∀ x : K, x ^ p ∈ V := fun x => mem_span_pMonomial_of_mem_frobeniusFieldRange p t (pow_mem_frobeniusFieldRange p x)
  obtain ⟨y, hy⟩ : ∃ y : K, y ∉ V := by
    by_contra hall
    push Not at hall
    have hb : IsPBasis p t := isPBasis_of_forall_eq_sum_of_isPIndependent p (fun f => (mem_span_pMonomial_iff_exists_sum p f).1 (hall f)) ht
    obtain ⟨u, hu⟩ := hN
    have h1 := finrank_frobeniusFieldRange_eq_pow_card_of_isPBasis p hb
    have h2 := finrank_frobeniusFieldRange_eq_pow_card_of_isPBasis p hu
    simp only [Fintype.card_fin] at h2
    have := Nat.pow_right_injective hp.out.two_le (h1.symm.trans h2)
    omega
  have hy0 : y ≠ 0 := fun h => hy (h ▸ V.zero_mem)
  obtain ⟨y', hy', hvy'⟩ : ∃ y' : K, y' ∉ V ∧ v y' ≤ 1 := by
    by_cases h1 : 1 < v y
    · refine ⟨y⁻¹ ^ (p - 1), fun hm => hy ?_, ?_⟩
      · have e : y = y ^ p * y⁻¹ ^ (p - 1) := by
          obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos hp.out.pos).symm⟩
          rw [hq, Nat.add_sub_cancel, pow_succ, mul_comm (y ^ q) y, mul_assoc, ← mul_pow,
            mul_inv_cancel₀ hy0, one_pow, mul_one]
        rw [e]
        exact V.mul_mem (hpow y) hm
      · rw [map_pow, map_inv₀]
        exact pow_le_one₀ zero_le (inv_le_one_of_one_le₀ h1.le)
    · exact ⟨y, hy, not_lt.1 h1⟩
  by_cases hs : s ∈ V
  · refine ⟨s + π ^ p * y', ?_, fun hm => hy' ?_⟩
    · rw [add_sub_cancel_left, map_mul, map_pow]
      calc v π ^ p * v y' ≤ v π ^ p := mul_le_of_le_one_right zero_le hvy'
        _ < 1 := pow_lt_one₀ zero_le hπ hp.out.ne_zero
    · have h1 : π ^ p * y' ∈ V := by
        have := V.sub_mem hm hs
        rwa [add_sub_cancel_left] at this
      have h2 : (π ^ p)⁻¹ ∈ V := V.inv_mem (hpow π)
      have := V.mul_mem h2 h1
      rwa [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hπ0), one_mul] at this
  · exact ⟨s, by simp, hs⟩

theorem exists_val_sub_lt_one_isPIndependent_sumElim (N : ℕ) (hN : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasPDegree p K N) {ι : Type} [Fintype ι] [DecidableEq ι]
    (t0 : ι → K) (ht0 : IsPIndependent p t0) {d : ℕ} (s : Fin d → K) (hcard : Fintype.card ι + d ≤ N) (π : K)
    (hπ0 : π ≠ 0) (hπ : v π < 1) :
    ∃ s' : Fin d → K, (∀ j, v (s' j - s j) < 1) ∧ IsPIndependent p (Sum.elim t0 s') := by
  classical
  induction d with
  | zero =>
    refine ⟨Fin.elim0, fun j => j.elim0, ?_⟩
    have h := isPIndependent_comp_equiv (Equiv.sumEmpty ι (Fin 0)) ht0
    convert h using 1
    funext x
    rcases x with i | j
    · rfl
    · exact j.elim0
  | succ d ih =>
    obtain ⟨s'', hs'', hind⟩ := ih (Fin.tail s) (by omega)
    obtain ⟨f, hf, hfV⟩ := exists_val_sub_lt_one_not_mem_span_pMonomial p v N hN (Sum.elim t0 s'') hind
      (by simp only [Fintype.card_sum, Fintype.card_fin]; omega) (s 0) π hπ0 hπ
    refine ⟨Fin.cons f s'', fun j => ?_, ?_⟩
    · refine Fin.cases ?_ (fun k => ?_) j
      · simpa using hf
      · simpa [Fin.tail] using hs'' k
    · have h1 := isPIndependent_optionFamily_of_not_mem_span p hind hfV
      have h2 := isPIndependent_comp_equiv (sumFinSuccEquivOption ι _) h1
      have h3 : optionFamily f (Sum.elim t0 s'') ∘ sumFinSuccEquivOption ι _ = Sum.elim t0 (Fin.cons f s'') := by
        funext x
        rcases x with i | j
        · rfl
        · refine Fin.cases ?_ (fun j => ?_) j <;> simp [sumFinSuccEquivOption, optionFamily]
      rwa [h3] at h2

end

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange.CenterLocalizationPBasis
