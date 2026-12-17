import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AdjoinElement
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open scoped NNReal
open Polynomial
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ResidueTranscendenceDegree
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.AlgebraicResidueExtensions

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem valuation_natCast_le_one (n : ℕ) : w (n : Ω) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ]; exact (w.map_add _ _).trans (max_le ih (by simp))

theorem valuation_eval_le_one {RP : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω} (hRP1 : ∀ f ∈ RP, w f ≤ 1) {θ : Ω} (hθ1 : w θ ≤ 1)
    {P : Polynomial Ω} (hP : ∀ i, P.coeff i ∈ RP) : w (P.eval θ) ≤ 1 := by
  rw [eval_eq_sum_range]
  refine w.map_sum_le fun i _ => ?_
  rw [map_mul, map_pow]
  exact mul_le_one' (hRP1 _ (hP i)) (pow_le_one' hθ1 _)

theorem valuation_eval_lt_one {RP : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω} (hRP1 : ∀ f ∈ RP, w f ≤ 1) {θ : Ω} (hθ1 : w θ ≤ 1)
    {P : Polynomial Ω} (hP : ∀ i, w (P.coeff i) < 1) : w (P.eval θ) < 1 := by
  rw [eval_eq_sum_range]
  refine w.map_sum_lt one_ne_zero fun i _ => ?_
  rw [map_mul, map_pow]
  calc w (P.coeff i) * w θ ^ i ≤ w (P.coeff i) * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one' hθ1 _) zero_le
    _ < 1 := by rw [mul_one]; exact hP i

theorem derivative_coeff_mem {RP : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω} {P : Polynomial Ω} (hP : ∀ i, P.coeff i ∈ RP) (i : ℕ) :
    (derivative P).coeff i ∈ RP := by
  rw [coeff_derivative]
  exact mul_mem (hP _) (by exact_mod_cast RP.natCast_mem (i + 1))

theorem memIdealSpanSupMaximalIdealOfBase_eval_of_derivative_eq_one {RP R : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω} {ι : Type} [Fintype ι] {u : ι → Ω} {θ : Ω}
    (hRR : RP ≤ R) (hθ : θ ∈ R) (hθ1 : w θ ≤ 1) (hRP1 : ∀ f ∈ RP, w f ≤ 1)
    (hRinv : ∀ f ∈ R, w f = 1 → f⁻¹ ∈ R)
    (hsmall : ∀ H : Polynomial Ω, (∀ i, H.coeff i ∈ RP) → (∀ i, w (H.coeff i) < 1) → MemIdealSpanSupMaximalIdealOfBase R u (H.eval θ))
    {h g : Polynomial Ω} (hm : IsResidueMinpolyLift w RP θ h) (hgc : ∀ i, g.coeff i ∈ RP) (hg0 : g.eval θ = 0)
    (hg1 : w ((derivative g).eval θ) = 1) : MemIdealSpanSupMaximalIdealOfBase R u (h.eval θ) := by
  obtain ⟨hmo, hhR, hh1, hmin⟩ := hm
  have hinj : Function.Injective (algebraMap RP Ω) := fun a b hab => Subtype.ext hab
  have hl : ∀ P : Polynomial Ω, (∀ i, P.coeff i ∈ RP) → P ∈ lifts (algebraMap RP Ω) := fun P hP =>
    (lifts_iff_coeff_lifts P).2 fun n => ⟨⟨_, hP n⟩, rfl⟩
  obtain ⟨hL, hLmap, -, hLmon⟩ := lifts_and_degree_eq_and_monic (hl h hhR) hmo
  obtain ⟨gL, gLmap, -⟩ := exists_degree_eq_of_mem_lifts (hl g hgc)
  have hcoef : ∀ p : Polynomial RP, ∀ i, (p.map (algebraMap RP Ω)).coeff i ∈ RP := fun p i => by
    rw [coeff_map]; exact (p.coeff i).2
  set Q := (gL /ₘ hL).map (algebraMap RP Ω) with hQ
  set Rm := (gL %ₘ hL).map (algebraMap RP Ω) with hRm
  have hsplit : g = Rm + h * Q := by
    rw [hQ, hRm, ← gLmap, ← hLmap, ← Polynomial.map_mul, ← Polynomial.map_add, modByMonic_add_div gL hL]
  have hdeg : Rm.degree < h.degree := by
    rw [hRm, ← hLmap, degree_map_eq_of_injective hinj, degree_map_eq_of_injective hinj]
    exact degree_modByMonic_lt _ hLmon
  have hQ1 : w (Q.eval θ) ≤ 1 := valuation_eval_le_one hRP1 hθ1 (hcoef _)
  have hRm1 : w (Rm.eval θ) < 1 := by
    have e : Rm.eval θ = -(h.eval θ * Q.eval θ) := by
      have := congrArg (Polynomial.eval θ) hsplit
      rw [eval_add, eval_mul, hg0] at this
      linear_combination -this
    rw [e, Valuation.map_neg, map_mul]
    calc w (h.eval θ) * w (Q.eval θ) ≤ w (h.eval θ) * 1 := mul_le_mul_of_nonneg_left hQ1 zero_le
      _ < 1 := by rw [mul_one]; exact hh1
  have hRmsmall := hmin Rm (hcoef _) hdeg hRm1
  have hd : (derivative g).eval θ = ((derivative h).eval θ * Q.eval θ +
      h.eval θ * (derivative Q).eval θ) + (derivative Rm).eval θ := by
    rw [hsplit, derivative_add, derivative_mul]; simp only [eval_add, eval_mul]; ring
  have hdRm : w ((derivative Rm).eval θ) < 1 := by
    refine valuation_eval_lt_one hRP1 hθ1 fun i => ?_
    rw [coeff_derivative, map_mul]
    calc w (Rm.coeff (i + 1)) * w ((i : Ω) + 1) ≤ w (Rm.coeff (i + 1)) * 1 :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast valuation_natCast_le_one (i + 1)) zero_le
      _ < 1 := by rw [mul_one]; exact hRmsmall _
  have hhQ' : w (h.eval θ * (derivative Q).eval θ) < 1 := by
    rw [map_mul]
    calc w (h.eval θ) * w ((derivative Q).eval θ) ≤ w (h.eval θ) * 1 :=
          mul_le_mul_of_nonneg_left (valuation_eval_le_one hRP1 hθ1 (derivative_coeff_mem (hcoef _))) zero_le
      _ < 1 := by rw [mul_one]; exact hh1
  have hA : w ((derivative h).eval θ * Q.eval θ) = 1 := by
    by_contra hne
    have hlt : w ((derivative h).eval θ * Q.eval θ) < 1 := by
      refine lt_of_le_of_ne ?_ hne
      rw [map_mul]; exact mul_le_one' (valuation_eval_le_one hRP1 hθ1 (derivative_coeff_mem hhR)) hQ1
    have := lt_of_le_of_lt (w.map_add _ _)
      (max_lt (lt_of_le_of_lt (w.map_add _ _) (max_lt hlt hhQ')) hdRm)
    rw [← hd, hg1] at this
    exact lt_irrefl _ this
  have hQe : w (Q.eval θ) = 1 := by
    refine le_antisymm hQ1 (not_lt.1 fun hlt => ?_)
    rw [map_mul] at hA
    have : w ((derivative h).eval θ) * w (Q.eval θ) < 1 :=
      calc w ((derivative h).eval θ) * w (Q.eval θ) ≤ 1 * w (Q.eval θ) :=
            mul_le_mul_of_nonneg_right (valuation_eval_le_one hRP1 hθ1 (derivative_coeff_mem hhR)) zero_le
        _ < 1 := by rw [one_mul]; exact hlt
    rw [hA] at this
    exact lt_irrefl _ this
  have hQ0 : Q.eval θ ≠ 0 := by
    intro h0; rw [h0, map_zero] at hQe; exact zero_ne_one hQe
  have hQR : Q.eval θ ∈ R := eval_mem_of_le hRR hθ (hcoef _)
  have e : h.eval θ = -(Q.eval θ)⁻¹ * Rm.eval θ := by
    have := congrArg (Polynomial.eval θ) hsplit
    rw [eval_add, eval_mul, hg0] at this
    field_simp
    linear_combination -this
  rw [e]
  exact (hsmall Rm (hcoef _) hRmsmall).mul_left (neg_mem (hRinv _ hQR hQe))

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ResidueTranscendenceDegree
