import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.ValuedFieldPropositions
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.ClosureInCompletion
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem valuation_coe_le_one_of_trivial {M : IntermediateField k Ω} (hM : ∀ c ∈ M, c ≠ 0 → w c = 1) (x : M) :
    w (x : Ω) ≤ 1 := by
  by_cases h : (x : Ω) = 0
  · simp [h]
  · rw [hM _ x.2 h]

theorem not_valuation_lt_one_of_trivial {M : IntermediateField k Ω} (hM : ∀ c ∈ M, c ≠ 0 → w c = 1) {a : Ω}
    (ha : IsIntegral M a) (ha0 : a ≠ 0) : ¬ w a < 1 := by
  intro hlt
  have h0 := minpoly.aeval M a
  rw [aeval_eq_sum_range, Finset.sum_range_succ'] at h0
  have hc0 : (((minpoly M a).coeff 0 : M) : Ω) ≠ 0 := by
    have := minpoly.coeff_zero_ne_zero ha ha0
    simpa using this
  have hv0 : w ((minpoly M a).coeff 0 • a ^ 0) = 1 := by
    rw [pow_zero, Algebra.smul_def, mul_one, IntermediateField.algebraMap_apply]
    exact hM _ (SetLike.coe_mem _) hc0
  have hs : w (∑ i ∈ Finset.range (minpoly M a).natDegree,
      (minpoly M a).coeff (i+1) • a ^ (i+1)) < 1 := by
    apply Valuation.map_sum_lt _ one_ne_zero
    intro i _
    rw [Algebra.smul_def, map_mul, IntermediateField.algebraMap_apply, map_pow]
    calc w _ * w a ^ (i+1) ≤ 1 * w a ^ (i+1) := by gcongr; exact valuation_coe_le_one_of_trivial hM _
      _ < 1 := by rw [one_mul]; exact pow_lt_one₀ zero_le hlt (Nat.succ_ne_zero i)
  rw [← hv0] at hs
  have := Valuation.map_add_eq_of_lt_right w hs
  rw [h0, hv0, map_zero] at this
  exact zero_ne_one this

theorem valuation_eq_one_of_trivial {M : IntermediateField k Ω} (hM : ∀ c ∈ M, c ≠ 0 → w c = 1) {a : Ω}
    (ha : IsIntegral M a) (ha0 : a ≠ 0) : w a = 1 := by
  rcases lt_trichotomy (w a) 1 with h | h | h
  · exact absurd h (not_valuation_lt_one_of_trivial hM ha ha0)
  · exact h
  · exfalso
    apply not_valuation_lt_one_of_trivial hM ha.inv (inv_ne_zero ha0)
    rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h

theorem isConjugateInvariantValuation_of_trivial {M : IntermediateField k Ω} (hM : ∀ c ∈ M, c ≠ 0 → w c = 1) : IsConjugateInvariantValuation w M := by
  intro a b ha hb
  have hirr := minpoly.irreducible ha
  have hbm : minpoly M b = minpoly M a :=
    (minpoly.eq_of_irreducible_of_monic hirr hb (minpoly.monic ha)).symm
  have hbi : IsIntegral M b := by
    by_contra h; rw [minpoly.eq_zero h] at hbm; exact (minpoly.ne_zero ha) hbm.symm
  by_cases ha0 : a = 0
  · subst ha0
    have : b = 0 := by
      rw [minpoly.zero] at hb; simpa using hb
    rw [this]
  · have hb0 : b ≠ 0 := by
      rintro rfl
      exact minpoly.coeff_zero_ne_zero ha ha0 (by
        rw [← hbm, minpoly.zero]; simp)
    rw [valuation_eq_one_of_trivial hM ha ha0, valuation_eq_one_of_trivial hM hbi hb0]

theorem isConjugateInvariantValuation_of_isSeparable {M : IntermediateField k Ω} (p : ℕ) [Fact p.Prime] [CharP k p]
    (h : ∀ a b : Ω, IsSeparable M a → aeval b (minpoly M a) = 0 → w b = w a) : IsConjugateInvariantValuation w M := by
  intro a b ha hb
  have : CharP M p := charP_of_injective_algebraMap (algebraMap k M).injective p
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hirr := minpoly.irreducible ha
  obtain ⟨n, g, hg, hgf⟩ := exists_separable_of_irreducible p hirr hp0
  have hq : 0 < p ^ n := pow_pos (Nat.pos_of_ne_zero hp0) n
  have hgm : g.Monic := by
    have := leadingCoeff_expand (f := g) hq
    rw [hgf, (minpoly.monic ha).leadingCoeff] at this
    exact this.symm
  have hgirr : Irreducible g := of_irreducible_expand hq.ne' (hgf ▸ hirr)
  have hag : aeval (a ^ p ^ n) g = 0 := by rw [← expand_aeval, hgf, minpoly.aeval]
  have hbg : aeval (b ^ p ^ n) g = 0 := by rw [← expand_aeval, hgf, hb]
  have hmin : minpoly M (a ^ p ^ n) = g :=
    (minpoly.eq_of_irreducible_of_monic hgirr hag hgm).symm
  have := h (a ^ p ^ n) (b ^ p ^ n) (by rw [IsSeparable, hmin]; exact hg) (by rw [hmin]; exact hbg)
  rw [map_pow, map_pow] at this
  exact (pow_left_inj₀ zero_le zero_le hq.ne').1 this

end Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.ClosureInCompletion
