import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.FamilyEvaluationNorm
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace ExpansionCoefficients
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Fact (ringExpChar Ω).Prime]
variable {L : IntermediateField k Ω} {m : ℕ} {b : Fin m → Ω} {r : Fin m → ℝ≥0}

theorem isNormNonincreasingOnDisc_iff {K : IntermediateField k Ω} (A : PowerSeriesFlow K) (t : ℝ≥0) :
    A.IsNormNonincreasingOnDisc t ↔ ∀ f e, ‖expansionCoeff A.τ e f‖ * (t : ℝ) ^ e ≤ ‖(f : Ω)‖ := by
  unfold PowerSeriesFlow.IsNormNonincreasingOnDisc PowerSeriesFlow.coeff
  simp only [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_pow, coe_nnnorm]

theorem isTightAt_iff {K : IntermediateField k Ω} (A : PowerSeriesFlow K) (t : ℝ≥0) :
    A.IsTightAt t ↔ ∃ (f : K) (e : ℕ), 0 < e ∧ (f : Ω) ≠ 0 ∧ ‖expansionCoeff A.τ e f‖ * (t : ℝ) ^ e = ‖(f : Ω)‖ := by
  unfold PowerSeriesFlow.IsTightAt PowerSeriesFlow.coeff
  simp only [← NNReal.coe_inj, NNReal.coe_mul, NNReal.coe_pow, coe_nnnorm]

section
variable (A : PowerSeriesFlow L) (hr : ∀ i, 0 < r i) (hG : IsGaussPoint (normValuation Ω) L.val b r)

theorem norm_expansionCoeff_evalFamily_mul_pow_le {t : ℝ≥0} (hfix : A.IsNormNonincreasingOnDisc t) (p : MvPolynomial (Fin m) L) (e : ℕ) :
    ‖expansionCoeff (extendedTaylorAlgHom A.τ hr hG A.τ0) e (evalFamily b p)‖ * (t : ℝ) ^ e ≤ ‖((evalFamily b p : adjoinFamily L b) : Ω)‖ := by
  rw [expansionCoeff_extendedTaylorAlgHom_evalFamily]
  refine norm_sum_mul_le_of_forall_le _ _ (by positivity) (norm_nonneg _) fun d _ => ?_
  rw [norm_mul, norm_prod_pow_eq_prod_radius_pow hG]
  calc ‖expansionCoeff A.τ e (p.coeff d)‖ * ((∏ i, r i ^ d i : ℝ≥0) : ℝ) * (t : ℝ) ^ e
      = (‖expansionCoeff A.τ e (p.coeff d)‖ * (t : ℝ) ^ e) * ((∏ i, r i ^ d i : ℝ≥0) : ℝ) := by ring
    _ ≤ ‖((p.coeff d : L) : Ω)‖ * ((∏ i, r i ^ d i : ℝ≥0) : ℝ) :=
        mul_le_mul_of_nonneg_right ((isNormNonincreasingOnDisc_iff A t).1 hfix _ _) (by positivity)
    _ ≤ _ := norm_coeff_mul_le_norm_evalFamily hG p d

theorem norm_expansionCoeff_evalFamily_mul_pow_lt {t : ℝ≥0} (hfix : A.IsNormNonincreasingOnDisc t) (hnt : ¬ A.IsTightAt t) (p : MvPolynomial (Fin m) L) (hp : evalFamily b p ≠ 0)
    (e : ℕ) (he : 0 < e) :
    ‖expansionCoeff (extendedTaylorAlgHom A.τ hr hG A.τ0) e (evalFamily b p)‖ * (t : ℝ) ^ e < ‖((evalFamily b p : adjoinFamily L b) : Ω)‖ := by
  have hpos : 0 < ‖((evalFamily b p : adjoinFamily L b) : Ω)‖ := norm_pos_iff.2 (by exact_mod_cast hp)
  rw [expansionCoeff_extendedTaylorAlgHom_evalFamily]
  refine norm_sum_mul_lt_of_forall_lt _ _ (by positivity) hpos fun d hd => ?_
  rw [norm_mul, norm_prod_pow_eq_prod_radius_pow hG]
  have hc : ((p.coeff d : L) : Ω) ≠ 0 := by
    have := MvPolynomial.mem_support_iff.1 hd; exact_mod_cast this
  have hlt : ‖expansionCoeff A.τ e (p.coeff d)‖ * (t : ℝ) ^ e < ‖((p.coeff d : L) : Ω)‖ := by
    refine lt_of_le_of_ne ((isNormNonincreasingOnDisc_iff A t).1 hfix _ _) fun h => hnt ((isTightAt_iff A t).2 ⟨p.coeff d, e, he, hc, h⟩)
  have hrp : 0 < ((∏ i, r i ^ d i : ℝ≥0) : ℝ) := by
    exact_mod_cast Finset.prod_pos fun i _ => pow_pos (hr i) _
  calc ‖expansionCoeff A.τ e (p.coeff d)‖ * ((∏ i, r i ^ d i : ℝ≥0) : ℝ) * (t : ℝ) ^ e
      = (‖expansionCoeff A.τ e (p.coeff d)‖ * (t : ℝ) ^ e) * ((∏ i, r i ^ d i : ℝ≥0) : ℝ) := by ring
    _ < ‖((p.coeff d : L) : Ω)‖ * ((∏ i, r i ^ d i : ℝ≥0) : ℝ) := mul_lt_mul_of_pos_right hlt hrp
    _ ≤ _ := norm_coeff_mul_le_norm_evalFamily hG p d

theorem norm_expansionCoeff_mul_pow_le_of_isNormNonincreasingOnDisc {t : ℝ≥0} (hfix : A.IsNormNonincreasingOnDisc t) (x : adjoinFamily L b) (e : ℕ) :
    ‖expansionCoeff (extendedTaylorAlgHom A.τ hr hG A.τ0) e x‖ * (t : ℝ) ^ e ≤ ‖(x : Ω)‖ := by
  obtain ⟨p, q, hq, rfl⟩ := exists_eq_evalFamily_div x
  rw [div_eq_mul_inv]
  have h := norm_expansionCoeff_mul_mul_pow_le (extendedTaylorAlgHom A.τ hr hG A.τ0) (t := t) (by positivity) (norm_nonneg _) (inv_nonneg.2 (norm_nonneg _))
    (norm_expansionCoeff_evalFamily_mul_pow_le A hr hG hfix p) (norm_expansionCoeff_inv_mul_pow_le _ (constantCoeff_extendedTaylorAlgHom A.τ hr hG A.τ0) (by positivity) hq (norm_expansionCoeff_evalFamily_mul_pow_le A hr hG hfix q)) e
  refine h.trans (le_of_eq ?_)
  push_cast; rw [norm_mul, norm_inv]

theorem norm_expansionCoeff_mul_pow_lt_of_not_isTightAt {t : ℝ≥0} (hfix : A.IsNormNonincreasingOnDisc t) (hnt : ¬ A.IsTightAt t) (x : adjoinFamily L b) (hx : x ≠ 0) (e : ℕ) (he : 0 < e) :
    ‖expansionCoeff (extendedTaylorAlgHom A.τ hr hG A.τ0) e x‖ * (t : ℝ) ^ e < ‖(x : Ω)‖ := by
  obtain ⟨p, q, hq, rfl⟩ := exists_eq_evalFamily_div x
  have hp : evalFamily b p ≠ 0 := by rintro h; apply hx; rw [h, zero_div]
  have hqn : 0 < ‖((evalFamily b q : adjoinFamily L b) : Ω)‖ := norm_pos_iff.2 (by exact_mod_cast hq)
  have hpn : 0 < ‖((evalFamily b p : adjoinFamily L b) : Ω)‖ := norm_pos_iff.2 (by exact_mod_cast hp)
  rw [div_eq_mul_inv]
  have h := norm_expansionCoeff_mul_mul_pow_lt (extendedTaylorAlgHom A.τ hr hG A.τ0) (t := t) (by positivity) hpn (inv_pos.2 hqn)
    (norm_expansionCoeff_evalFamily_mul_pow_le A hr hG hfix p) (norm_expansionCoeff_inv_mul_pow_le _ (constantCoeff_extendedTaylorAlgHom A.τ hr hG A.τ0) (by positivity) hq (norm_expansionCoeff_evalFamily_mul_pow_le A hr hG hfix q))
    (norm_expansionCoeff_evalFamily_mul_pow_lt A hr hG hfix hnt p hp)
    (norm_expansionCoeff_inv_mul_pow_lt _ (constantCoeff_extendedTaylorAlgHom A.τ hr hG A.τ0) (by positivity) hq (norm_expansionCoeff_evalFamily_mul_pow_le A hr hG hfix q) (norm_expansionCoeff_evalFamily_mul_pow_lt A hr hG hfix hnt q hq)) e he
  refine h.trans_le (le_of_eq ?_)
  push_cast; rw [norm_mul, norm_inv]

variable (hr1 : ∀ i, r i ≤ 1)

theorem extendedTranslation_coeff (x : adjoinFamily L b) (e : ℕ) : (extendedTranslation A hr hG hr1).coeff e x = expansionCoeff (extendedTaylorAlgHom A.τ hr hG A.τ0) e x := rfl

theorem extendedTranslation_isNormNonincreasingOnDisc_iff (t : ℝ≥0) : (extendedTranslation A hr hG hr1).IsNormNonincreasingOnDisc t ↔ A.IsNormNonincreasingOnDisc t := by
  constructor
  · intro h f e
    have := h (inclusion b f) e
    rw [extendedTranslation_coeff, expansionCoeff_extendedTaylorAlgHom_inclusion] at this
    exact this
  · intro h
    rw [isNormNonincreasingOnDisc_iff]
    intro f e
    exact norm_expansionCoeff_mul_pow_le_of_isNormNonincreasingOnDisc A hr hG h f e

theorem extendedTranslation_radius : (extendedTranslation A hr hG hr1).radius = A.radius := by
  unfold PowerSeriesFlow.radius
  have : {t | t ≤ 1 ∧ (extendedTranslation A hr hG hr1).IsNormNonincreasingOnDisc t} = {t | t ≤ 1 ∧ A.IsNormNonincreasingOnDisc t} := by
    ext t; simp only [Set.mem_setOf_eq, extendedTranslation_isNormNonincreasingOnDisc_iff]
  rw [this]; rfl

theorem extendedTranslation_isTightAt_iff (t : ℝ≥0) (hfix : A.IsNormNonincreasingOnDisc t) : (extendedTranslation A hr hG hr1).IsTightAt t ↔ A.IsTightAt t := by
  constructor
  · intro h
    by_contra hnt
    obtain ⟨f, e, he, hf, heq⟩ := (isTightAt_iff _ t).1 h
    have hf' : f ≠ 0 := fun h' => hf (by rw [h']; rfl)
    exact absurd heq (ne_of_lt (norm_expansionCoeff_mul_pow_lt_of_not_isTightAt A hr hG hfix hnt f hf' e he))
  · rintro ⟨f, e, he, hf, heq⟩
    refine ⟨inclusion b f, e, he, hf, ?_⟩
    rw [extendedTranslation_coeff, expansionCoeff_extendedTaylorAlgHom_inclusion]; exact heq

end

end ExpansionCoefficients
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
