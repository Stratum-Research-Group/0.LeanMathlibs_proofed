import Desingularization.SemistableReduction.StableCharts.EvalAdjoinedNorms
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
namespace LawPowerSeries
open Desingularization.SemistableReduction.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} {m : ℕ} {b : Fin m → Ω} {r : Fin m → ℝ≥0}

theorem isNormNonincreasingOnDisc_iff {K : IntermediateField k Ω} (A : FormalFlow K) (t : ℝ≥0) :
    A.IsNormNonincreasingOnDisc t ↔ ∀ f e, ‖powerSeriesCoeff A.τ e f‖ * (t : ℝ) ^ e ≤ ‖(f : Ω)‖ := by
  unfold FormalFlow.IsNormNonincreasingOnDisc FormalFlow.coeff
  simp only [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_pow, coe_nnnorm]

theorem isTight_iff {K : IntermediateField k Ω} (A : FormalFlow K) (t : ℝ≥0) :
    A.IsTight t ↔ ∃ (f : K) (e : ℕ), 0 < e ∧ (f : Ω) ≠ 0 ∧ ‖powerSeriesCoeff A.τ e f‖ * (t : ℝ) ^ e = ‖(f : Ω)‖ := by
  unfold FormalFlow.IsTight FormalFlow.coeff
  simp only [← NNReal.coe_inj, NNReal.coe_mul, NNReal.coe_pow, coe_nnnorm]

section
variable (A : FormalFlow L) (hr : ∀ i, 0 < r i) (hG : IsGaussTuple (normValuation Ω) L.val b r)

theorem norm_powerSeriesCoeff_evalAdjoined_mul_pow_le {t : ℝ≥0} (hfix : A.IsNormNonincreasingOnDisc t) (p : MvPolynomial (Fin m) L) (e : ℕ) :
    ‖powerSeriesCoeff (seriesExtensionAlgHom A.τ hr hG A.τ0) e (evalAdjoined b p)‖ * (t : ℝ) ^ e ≤ ‖((evalAdjoined b p : adjoinTuple L b) : Ω)‖ := by
  rw [powerSeriesCoeff_evalAdjoined]
  refine norm_sum_mul_le_of_forall_le _ _ (by positivity) (norm_nonneg _) fun d _ => ?_
  rw [norm_mul, norm_prod_pow_of_isGaussTuple hG]
  calc ‖powerSeriesCoeff A.τ e (p.coeff d)‖ * ((∏ i, r i ^ d i : ℝ≥0) : ℝ) * (t : ℝ) ^ e
      = (‖powerSeriesCoeff A.τ e (p.coeff d)‖ * (t : ℝ) ^ e) * ((∏ i, r i ^ d i : ℝ≥0) : ℝ) := by ring
    _ ≤ ‖((p.coeff d : L) : Ω)‖ * ((∏ i, r i ^ d i : ℝ≥0) : ℝ) :=
        mul_le_mul_of_nonneg_right ((isNormNonincreasingOnDisc_iff A t).1 hfix _ _) (by positivity)
    _ ≤ _ := norm_coeff_mul_prod_le_norm_evalAdjoined hG p d

theorem norm_powerSeriesCoeff_evalAdjoined_mul_pow_lt {t : ℝ≥0} (hfix : A.IsNormNonincreasingOnDisc t) (hnt : ¬ A.IsTight t) (p : MvPolynomial (Fin m) L) (hp : evalAdjoined b p ≠ 0)
    (e : ℕ) (he : 0 < e) :
    ‖powerSeriesCoeff (seriesExtensionAlgHom A.τ hr hG A.τ0) e (evalAdjoined b p)‖ * (t : ℝ) ^ e < ‖((evalAdjoined b p : adjoinTuple L b) : Ω)‖ := by
  have hpos : 0 < ‖((evalAdjoined b p : adjoinTuple L b) : Ω)‖ := norm_pos_iff.2 (by exact_mod_cast hp)
  rw [powerSeriesCoeff_evalAdjoined]
  refine norm_sum_mul_lt_of_forall_lt _ _ (by positivity) hpos fun d hd => ?_
  rw [norm_mul, norm_prod_pow_of_isGaussTuple hG]
  have hc : ((p.coeff d : L) : Ω) ≠ 0 := by
    have := MvPolynomial.mem_support_iff.1 hd; exact_mod_cast this
  have hlt : ‖powerSeriesCoeff A.τ e (p.coeff d)‖ * (t : ℝ) ^ e < ‖((p.coeff d : L) : Ω)‖ := by
    refine lt_of_le_of_ne ((isNormNonincreasingOnDisc_iff A t).1 hfix _ _) fun h => hnt ((isTight_iff A t).2 ⟨p.coeff d, e, he, hc, h⟩)
  have hrp : 0 < ((∏ i, r i ^ d i : ℝ≥0) : ℝ) := by
    exact_mod_cast Finset.prod_pos fun i _ => pow_pos (hr i) _
  calc ‖powerSeriesCoeff A.τ e (p.coeff d)‖ * ((∏ i, r i ^ d i : ℝ≥0) : ℝ) * (t : ℝ) ^ e
      = (‖powerSeriesCoeff A.τ e (p.coeff d)‖ * (t : ℝ) ^ e) * ((∏ i, r i ^ d i : ℝ≥0) : ℝ) := by ring
    _ < ‖((p.coeff d : L) : Ω)‖ * ((∏ i, r i ^ d i : ℝ≥0) : ℝ) := mul_lt_mul_of_pos_right hlt hrp
    _ ≤ _ := norm_coeff_mul_prod_le_norm_evalAdjoined hG p d

theorem norm_powerSeriesCoeff_mul_pow_le {t : ℝ≥0} (hfix : A.IsNormNonincreasingOnDisc t) (x : adjoinTuple L b) (e : ℕ) :
    ‖powerSeriesCoeff (seriesExtensionAlgHom A.τ hr hG A.τ0) e x‖ * (t : ℝ) ^ e ≤ ‖(x : Ω)‖ := by
  obtain ⟨p, q, hq, rfl⟩ := exists_eq_evalAdjoined_div x
  rw [div_eq_mul_inv]
  have h := norm_powerSeriesCoeff_mul_mul_pow_le (seriesExtensionAlgHom A.τ hr hG A.τ0) (t := t) (by positivity) (norm_nonneg _) (inv_nonneg.2 (norm_nonneg _))
    (norm_powerSeriesCoeff_evalAdjoined_mul_pow_le A hr hG hfix p) (norm_powerSeriesCoeff_inv_mul_pow_le _ (constantCoeff_seriesExtensionAlgHom A.τ hr hG A.τ0) (by positivity) hq (norm_powerSeriesCoeff_evalAdjoined_mul_pow_le A hr hG hfix q)) e
  refine h.trans (le_of_eq ?_)
  push_cast; rw [norm_mul, norm_inv]

theorem norm_powerSeriesCoeff_mul_pow_lt {t : ℝ≥0} (hfix : A.IsNormNonincreasingOnDisc t) (hnt : ¬ A.IsTight t) (x : adjoinTuple L b) (hx : x ≠ 0) (e : ℕ) (he : 0 < e) :
    ‖powerSeriesCoeff (seriesExtensionAlgHom A.τ hr hG A.τ0) e x‖ * (t : ℝ) ^ e < ‖(x : Ω)‖ := by
  obtain ⟨p, q, hq, rfl⟩ := exists_eq_evalAdjoined_div x
  have hp : evalAdjoined b p ≠ 0 := by rintro h; apply hx; rw [h, zero_div]
  have hqn : 0 < ‖((evalAdjoined b q : adjoinTuple L b) : Ω)‖ := norm_pos_iff.2 (by exact_mod_cast hq)
  have hpn : 0 < ‖((evalAdjoined b p : adjoinTuple L b) : Ω)‖ := norm_pos_iff.2 (by exact_mod_cast hp)
  rw [div_eq_mul_inv]
  have h := norm_powerSeriesCoeff_mul_mul_pow_lt (seriesExtensionAlgHom A.τ hr hG A.τ0) (t := t) (by positivity) hpn (inv_pos.2 hqn)
    (norm_powerSeriesCoeff_evalAdjoined_mul_pow_le A hr hG hfix p) (norm_powerSeriesCoeff_inv_mul_pow_le _ (constantCoeff_seriesExtensionAlgHom A.τ hr hG A.τ0) (by positivity) hq (norm_powerSeriesCoeff_evalAdjoined_mul_pow_le A hr hG hfix q))
    (norm_powerSeriesCoeff_evalAdjoined_mul_pow_lt A hr hG hfix hnt p hp)
    (norm_powerSeriesCoeff_inv_mul_pow_lt _ (constantCoeff_seriesExtensionAlgHom A.τ hr hG A.τ0) (by positivity) hq (norm_powerSeriesCoeff_evalAdjoined_mul_pow_le A hr hG hfix q) (norm_powerSeriesCoeff_evalAdjoined_mul_pow_lt A hr hG hfix hnt q hq)) e he
  refine h.trans_le (le_of_eq ?_)
  push_cast; rw [norm_mul, norm_inv]

variable (hr1 : ∀ i, r i ≤ 1)

theorem extendToAdjoin_coeff (x : adjoinTuple L b) (e : ℕ) : (extendToAdjoin A hr hG hr1).coeff e x = powerSeriesCoeff (seriesExtensionAlgHom A.τ hr hG A.τ0) e x := rfl

theorem extendToAdjoin_isNormNonincreasingOnDisc_iff (t : ℝ≥0) : (extendToAdjoin A hr hG hr1).IsNormNonincreasingOnDisc t ↔ A.IsNormNonincreasingOnDisc t := by
  constructor
  · intro h f e
    have := h (baseInclusion b f) e
    rw [extendToAdjoin_coeff, powerSeriesCoeff_seriesExtensionAlgHom_baseInclusion] at this
    exact this
  · intro h
    rw [isNormNonincreasingOnDisc_iff]
    intro f e
    exact norm_powerSeriesCoeff_mul_pow_le A hr hG h f e

theorem extendToAdjoin_radius : (extendToAdjoin A hr hG hr1).radius = A.radius := by
  unfold FormalFlow.radius
  have : {t | t ≤ 1 ∧ (extendToAdjoin A hr hG hr1).IsNormNonincreasingOnDisc t} = {t | t ≤ 1 ∧ A.IsNormNonincreasingOnDisc t} := by
    ext t; simp only [Set.mem_setOf_eq, extendToAdjoin_isNormNonincreasingOnDisc_iff]
  rw [this]; rfl

theorem extendToAdjoin_isTight_iff (t : ℝ≥0) (hfix : A.IsNormNonincreasingOnDisc t) : (extendToAdjoin A hr hG hr1).IsTight t ↔ A.IsTight t := by
  constructor
  · intro h
    by_contra hnt
    obtain ⟨f, e, he, hf, heq⟩ := (isTight_iff _ t).1 h
    have hf' : f ≠ 0 := fun h' => hf (by rw [h']; rfl)
    exact absurd heq (ne_of_lt (norm_powerSeriesCoeff_mul_pow_lt A hr hG hfix hnt f hf' e he))
  · rintro ⟨f, e, he, hf, heq⟩
    refine ⟨baseInclusion b f, e, he, hf, ?_⟩
    rw [extendToAdjoin_coeff, powerSeriesCoeff_seriesExtensionAlgHom_baseInclusion]; exact heq

end

end LawPowerSeries
end Desingularization.SemistableReduction.FormalFlows
