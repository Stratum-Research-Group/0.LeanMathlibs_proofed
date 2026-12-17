import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarIndependence.GaussValuationCharacterization
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarIndependence.AlgebraicHenselian
open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm

theorem isTorsion_quotient_valueGroup_of_isAlgebraic (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω)
    (hG : IsGaussValuation p w C) (hF : FiniteOver p w C) : torsionPart p w C := by
  intro hp hS L r s hL hI x0 hx0L hx0
  obtain ⟨W0', hW0'⟩ := hI.2.1.1
  have hW0 : ∀ Q : MvPolynomial (Fin s) C, (∀ d, w ((Q.coeff d : C) : Ω) ≤ 1) →
      (∃ d, w ((Q.coeff d : C) : Ω) = 1) → w (evalWeight C (fun l => (W0' l : Ω)) Q) = 1 := by
    intro Q h1 h2
    have := hW0' Q h1 h2
    show w (MvPolynomial.aeval (fun l => (W0' l : Ω)) Q) = 1
    rw [← aeval_coe]; exact this
  obtain ⟨D, hD⟩ := hF hp hS L r s hL hI x0 (fun l => W0' l) hx0L (fun l => (W0' l).2) hx0 hW0
  refine ⟨D, fun b hb hb0 => ?_⟩
  obtain ⟨e, n, heE, hn0, hnD, hen, hsum⟩ := hD b hb
  have hwb : w b ≠ 0 := (Valuation.ne_zero_iff w).2 hb0
  have key : ∀ i j, i < j → j ≤ n → w (e i * b ^ i) = w (e j * b ^ j) → w (e j * b ^ j) ≠ 0 →
      ∃ j' : ℕ, 0 < j' ∧ j' ≤ D ∧ ∃ (γ : C) (α : Fin r → ℤ), γ ≠ 0 ∧
        w b ^ j' = w (γ : Ω) * ∏ i, w (x0 i) ^ α i := by
    intro i j hij hjn heq hne
    have hej : e j ≠ 0 := by intro h; rw [h, zero_mul, map_zero] at hne; exact hne rfl
    have hei : e i ≠ 0 := by
      intro h; rw [h, zero_mul, map_zero] at heq; exact hne heq.symm
    obtain ⟨γ1, α1, hγ1, h1⟩ := hG hp hS r s x0 _ hx0 hW0 (e i) (heE i) hei
    obtain ⟨γ2, α2, hγ2, h2⟩ := hG hp hS r s x0 _ hx0 hW0 (e j) (heE j) hej
    refine ⟨j - i, by omega, by omega, γ1 / γ2, α1 - α2, div_ne_zero hγ1 hγ2, ?_⟩
    have hxne : ∀ l, w (x0 l) ≠ 0 := fun l => (Valuation.ne_zero_iff w).2 (hx0.1 l)
    have hP2 : (∏ l, w (x0 l) ^ α2 l) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun l _ => zpow_ne_zero _ (hxne l)
    have hg2 : w (γ2 : Ω) ≠ 0 := (Valuation.ne_zero_iff w).2 (by simpa using hγ2)
    have hwej : w (e j) ≠ 0 := (Valuation.ne_zero_iff w).2 hej
    have hpow : w b ^ j = w b ^ i * w b ^ (j - i) := by rw [← pow_add]; congr 1; omega
    rw [map_mul, map_mul, map_pow, map_pow, hpow] at heq
    have h3 : w (e i) = w (e j) * w b ^ (j - i) := by
      have hbi : w b ^ i ≠ 0 := pow_ne_zero _ hwb
      apply mul_right_cancel₀ hbi
      rw [heq]; ring
    have hc : ((γ1 / γ2 : C) : Ω) = (γ1 : Ω) / (γ2 : Ω) := map_div₀ C.subtype γ1 γ2
    rw [hc, map_div₀]
    simp_rw [Pi.sub_apply, zpow_sub₀ (hxne _)]
    rw [Finset.prod_div_distrib, ← mul_div_mul_comm, ← h1, ← h2, h3]
    field_simp
  have hne : (Finset.range (n + 1)).Nonempty := ⟨0, by simp⟩
  obtain ⟨i0, hi0, hmax⟩ := (Finset.range (n + 1)).exists_max_image (fun i => w (e i * b ^ i)) hne
  have hTn : w (e n * b ^ n) ≠ 0 := by rw [hen, one_mul, map_pow]; exact pow_ne_zero _ hwb
  have hT0 : w (e i0 * b ^ i0) ≠ 0 := fun h =>
    hTn (le_antisymm (h ▸ hmax n (by simp)) zero_le')
  have hex : ∃ j ∈ Finset.range (n + 1), j ≠ i0 ∧ w (e j * b ^ j) = w (e i0 * b ^ i0) := by
    by_contra hno
    push_neg at hno
    have := w.map_sum_eq_of_lt hi0 (fun j hj => by
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hj
      exact lt_of_le_of_ne (hmax j hj.1) (hno j hj.1 hj.2))
    rw [hsum, map_zero] at this
    exact hT0 this.symm
  obtain ⟨j, hj, hji, hjeq⟩ := hex
  rw [Finset.mem_range] at hj hi0
  rcases lt_or_gt_of_ne hji with h | h
  · exact key j i0 h (by omega) hjeq hT0
  · exact key i0 j h (by omega) hjeq.symm (hjeq ▸ hT0)

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation
