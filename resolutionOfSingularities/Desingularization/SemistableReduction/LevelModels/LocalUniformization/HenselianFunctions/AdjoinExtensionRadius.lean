import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.EvalAtAdjoined
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
namespace LawPowerSeriesCoefficients
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} {m : ℕ} {b : Fin m → Ω} {r : Fin m → ℝ≥0}

theorem isContractiveOnDisc_iff {K : IntermediateField k Ω} (A : FormalFlow K) (t : ℝ≥0) :
    A.IsContractiveOnDisc t ↔ ∀ f e, ‖seriesCoeff A.τ e f‖ * (t : ℝ) ^ e ≤ ‖(f : Ω)‖ := by
  unfold FormalFlow.IsContractiveOnDisc FormalFlow.coeff
  simp only [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_pow, coe_nnnorm]

theorem isTightAt_iff {K : IntermediateField k Ω} (A : FormalFlow K) (t : ℝ≥0) :
    A.IsTightAt t ↔ ∃ (f : K) (e : ℕ), 0 < e ∧ (f : Ω) ≠ 0 ∧ ‖seriesCoeff A.τ e f‖ * (t : ℝ) ^ e = ‖(f : Ω)‖ := by
  unfold FormalFlow.IsTightAt FormalFlow.coeff
  simp only [← NNReal.coe_inj, NNReal.coe_mul, NNReal.coe_pow, coe_nnnorm]

section
variable (A : FormalFlow L) (hr : ∀ i, 0 < r i) (hG : IsGaussTuple (normValuation Ω) L.val b r)

theorem norm_seriesCoeff_evalAtAdjoined_mul_pow_le {t : ℝ≥0} (hfix : A.IsContractiveOnDisc t) (p : MvPolynomial (Fin m) L) (e : ℕ) :
    ‖seriesCoeff (extendedSeriesAlgHom A.τ hr hG A.τ0) e (evalAtAdjoined b p)‖ * (t : ℝ) ^ e ≤ ‖((evalAtAdjoined b p : adjoinParams L b) : Ω)‖ := by
  rw [seriesCoeff_extendedSeriesAlgHom_evalAtAdjoined]
  refine norm_sum_mul_le_of_forall_le _ _ (by positivity) (norm_nonneg _) fun d _ => ?_
  rw [norm_mul, norm_prod_pow_eq hG]
  calc ‖seriesCoeff A.τ e (p.coeff d)‖ * ((∏ i, r i ^ d i : ℝ≥0) : ℝ) * (t : ℝ) ^ e
      = (‖seriesCoeff A.τ e (p.coeff d)‖ * (t : ℝ) ^ e) * ((∏ i, r i ^ d i : ℝ≥0) : ℝ) := by ring
    _ ≤ ‖((p.coeff d : L) : Ω)‖ * ((∏ i, r i ^ d i : ℝ≥0) : ℝ) :=
        mul_le_mul_of_nonneg_right ((isContractiveOnDisc_iff A t).1 hfix _ _) (by positivity)
    _ ≤ _ := norm_coeff_mul_le_norm_evalAtAdjoined hG p d

theorem norm_seriesCoeff_evalAtAdjoined_mul_pow_lt {t : ℝ≥0} (hfix : A.IsContractiveOnDisc t) (hnt : ¬ A.IsTightAt t) (p : MvPolynomial (Fin m) L) (hp : evalAtAdjoined b p ≠ 0)
    (e : ℕ) (he : 0 < e) :
    ‖seriesCoeff (extendedSeriesAlgHom A.τ hr hG A.τ0) e (evalAtAdjoined b p)‖ * (t : ℝ) ^ e < ‖((evalAtAdjoined b p : adjoinParams L b) : Ω)‖ := by
  have hpos : 0 < ‖((evalAtAdjoined b p : adjoinParams L b) : Ω)‖ := norm_pos_iff.2 (by exact_mod_cast hp)
  rw [seriesCoeff_extendedSeriesAlgHom_evalAtAdjoined]
  refine norm_sum_mul_lt_of_forall_lt _ _ (by positivity) hpos fun d hd => ?_
  rw [norm_mul, norm_prod_pow_eq hG]
  have hc : ((p.coeff d : L) : Ω) ≠ 0 := by
    have := MvPolynomial.mem_support_iff.1 hd; exact_mod_cast this
  have hlt : ‖seriesCoeff A.τ e (p.coeff d)‖ * (t : ℝ) ^ e < ‖((p.coeff d : L) : Ω)‖ := by
    refine lt_of_le_of_ne ((isContractiveOnDisc_iff A t).1 hfix _ _) fun h => hnt ((isTightAt_iff A t).2 ⟨p.coeff d, e, he, hc, h⟩)
  have hrp : 0 < ((∏ i, r i ^ d i : ℝ≥0) : ℝ) := by
    exact_mod_cast Finset.prod_pos fun i _ => pow_pos (hr i) _
  calc ‖seriesCoeff A.τ e (p.coeff d)‖ * ((∏ i, r i ^ d i : ℝ≥0) : ℝ) * (t : ℝ) ^ e
      = (‖seriesCoeff A.τ e (p.coeff d)‖ * (t : ℝ) ^ e) * ((∏ i, r i ^ d i : ℝ≥0) : ℝ) := by ring
    _ < ‖((p.coeff d : L) : Ω)‖ * ((∏ i, r i ^ d i : ℝ≥0) : ℝ) := mul_lt_mul_of_pos_right hlt hrp
    _ ≤ _ := norm_coeff_mul_le_norm_evalAtAdjoined hG p d

theorem norm_seriesCoeff_mul_pow_le_of_isContractiveOnDisc {t : ℝ≥0} (hfix : A.IsContractiveOnDisc t) (x : adjoinParams L b) (e : ℕ) :
    ‖seriesCoeff (extendedSeriesAlgHom A.τ hr hG A.τ0) e x‖ * (t : ℝ) ^ e ≤ ‖(x : Ω)‖ := by
  obtain ⟨p, q, hq, rfl⟩ := exists_eq_evalAtAdjoined_div x
  rw [div_eq_mul_inv]
  have h := norm_seriesCoeff_mul_mul_pow_le (extendedSeriesAlgHom A.τ hr hG A.τ0) (t := t) (by positivity) (norm_nonneg _) (inv_nonneg.2 (norm_nonneg _))
    (norm_seriesCoeff_evalAtAdjoined_mul_pow_le A hr hG hfix p) (norm_seriesCoeff_inv_mul_pow_le _ (constantCoeff_extendedSeriesAlgHom A.τ hr hG A.τ0) (by positivity) hq (norm_seriesCoeff_evalAtAdjoined_mul_pow_le A hr hG hfix q)) e
  refine h.trans (le_of_eq ?_)
  push_cast; rw [norm_mul, norm_inv]

theorem norm_seriesCoeff_mul_pow_lt_of_not_isTightAt {t : ℝ≥0} (hfix : A.IsContractiveOnDisc t) (hnt : ¬ A.IsTightAt t) (x : adjoinParams L b) (hx : x ≠ 0) (e : ℕ) (he : 0 < e) :
    ‖seriesCoeff (extendedSeriesAlgHom A.τ hr hG A.τ0) e x‖ * (t : ℝ) ^ e < ‖(x : Ω)‖ := by
  obtain ⟨p, q, hq, rfl⟩ := exists_eq_evalAtAdjoined_div x
  have hp : evalAtAdjoined b p ≠ 0 := by rintro h; apply hx; rw [h, zero_div]
  have hqn : 0 < ‖((evalAtAdjoined b q : adjoinParams L b) : Ω)‖ := norm_pos_iff.2 (by exact_mod_cast hq)
  have hpn : 0 < ‖((evalAtAdjoined b p : adjoinParams L b) : Ω)‖ := norm_pos_iff.2 (by exact_mod_cast hp)
  rw [div_eq_mul_inv]
  have h := norm_seriesCoeff_mul_mul_pow_lt (extendedSeriesAlgHom A.τ hr hG A.τ0) (t := t) (by positivity) hpn (inv_pos.2 hqn)
    (norm_seriesCoeff_evalAtAdjoined_mul_pow_le A hr hG hfix p) (norm_seriesCoeff_inv_mul_pow_le _ (constantCoeff_extendedSeriesAlgHom A.τ hr hG A.τ0) (by positivity) hq (norm_seriesCoeff_evalAtAdjoined_mul_pow_le A hr hG hfix q))
    (norm_seriesCoeff_evalAtAdjoined_mul_pow_lt A hr hG hfix hnt p hp)
    (norm_seriesCoeff_inv_mul_pow_lt _ (constantCoeff_extendedSeriesAlgHom A.τ hr hG A.τ0) (by positivity) hq (norm_seriesCoeff_evalAtAdjoined_mul_pow_le A hr hG hfix q) (norm_seriesCoeff_evalAtAdjoined_mul_pow_lt A hr hG hfix hnt q hq)) e he
  refine h.trans_le (le_of_eq ?_)
  push_cast; rw [norm_mul, norm_inv]

variable (hr1 : ∀ i, r i ≤ 1)

theorem adjoinExtension_coeff (x : adjoinParams L b) (e : ℕ) : (adjoinExtension A hr hG hr1).coeff e x = seriesCoeff (extendedSeriesAlgHom A.τ hr hG A.τ0) e x := rfl

theorem adjoinExtension_isContractiveOnDisc_iff (t : ℝ≥0) : (adjoinExtension A hr hG hr1).IsContractiveOnDisc t ↔ A.IsContractiveOnDisc t := by
  constructor
  · intro h f e
    have := h (baseInclusion b f) e
    rw [adjoinExtension_coeff, seriesCoeff_extendedSeriesAlgHom_baseInclusion] at this
    exact this
  · intro h
    rw [isContractiveOnDisc_iff]
    intro f e
    exact norm_seriesCoeff_mul_pow_le_of_isContractiveOnDisc A hr hG h f e

theorem adjoinExtension_radius : (adjoinExtension A hr hG hr1).radius = A.radius := by
  unfold FormalFlow.radius
  have : {t | t ≤ 1 ∧ (adjoinExtension A hr hG hr1).IsContractiveOnDisc t} = {t | t ≤ 1 ∧ A.IsContractiveOnDisc t} := by
    ext t; simp only [Set.mem_setOf_eq, adjoinExtension_isContractiveOnDisc_iff]
  rw [this]; rfl

theorem adjoinExtension_isTightAt_iff (t : ℝ≥0) (hfix : A.IsContractiveOnDisc t) : (adjoinExtension A hr hG hr1).IsTightAt t ↔ A.IsTightAt t := by
  constructor
  · intro h
    by_contra hnt
    obtain ⟨f, e, he, hf, heq⟩ := (isTightAt_iff _ t).1 h
    have hf' : f ≠ 0 := fun h' => hf (by rw [h']; rfl)
    exact absurd heq (ne_of_lt (norm_seriesCoeff_mul_pow_lt_of_not_isTightAt A hr hG hfix hnt f hf' e he))
  · rintro ⟨f, e, he, hf, heq⟩
    refine ⟨baseInclusion b f, e, he, hf, ?_⟩
    rw [adjoinExtension_coeff, seriesCoeff_extendedSeriesAlgHom_baseInclusion]; exact heq

end

end LawPowerSeriesCoefficients
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
