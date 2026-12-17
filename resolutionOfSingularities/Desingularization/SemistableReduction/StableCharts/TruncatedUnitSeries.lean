import Desingularization.MathlibCompat.RingHom
import Desingularization.SemistableReduction.StableCharts.LiftedPolynomial
open IntermediateField Filter Topology
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.FormalFlows

open Desingularization.SemistableReduction.LocalMonomialization

namespace HenselianPresentation

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} {A : FormalFlow L} {z' : L}

theorem coeff_toPowerSeries_mul_pow_div_mem_integer (H : RadiusHypotheses A z') {f : L} (hf : (f : Ω) ≠ 0) (e : ℕ) :
    PowerSeries.coeff e (A.τ f) * z' ^ e / f ∈ (Desingularization.restrict (normValuation Ω) L).integer := by
  apply mem_integer_of_norm_le_one
  rw [IntermediateField.coe_div, MulMemClass.coe_mul, norm_div, norm_mul, SubmonoidClass.coe_pow,
    norm_pow, div_le_one (norm_pos_iff.2 hf)]
  exact norm_coeff_mul_pow_le H f e

noncomputable def truncatedUnitSeries (H : RadiusHypotheses A z') {f : L} (hf : (f : Ω) ≠ 0) (N : ℕ) :
    MvPolynomial (Fin 1) (Desingularization.restrict (normValuation Ω) L).integer :=
  ∑ e ∈ Finset.range (N + 1), MvPolynomial.C (⟨_, coeff_toPowerSeries_mul_pow_div_mem_integer H hf e⟩ : (Desingularization.restrict (normValuation Ω) L).integer) * MvPolynomial.X 0 ^ e

theorem evalPoint_truncatedUnitSeries (H : RadiusHypotheses A z') {f : L} (hf : (f : Ω) ≠ 0) (N : ℕ) (P : L →ₐ[k] Ω) (s : Fin 1 → Ω) :
    Desingularization.HenselianFunctions.evalPoint (restrictPoint P (Desingularization.restrict (normValuation Ω) L).integer) s (truncatedUnitSeries H hf N) =
      (∑ e ∈ Finset.range (N + 1), seriesTerm A P (P z' * s 0) f e) / P f := by
  rw [Finset.sum_div]
  simp only [truncatedUnitSeries, RingHom.map_finsetSum, map_mul, map_pow]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Desingularization.HenselianFunctions.evalPoint, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, restrictPoint,
    RingHom.coe_comp, Function.comp_apply, Subring.coe_subtype, seriesTerm]
  change P (PowerSeries.coeff e (A.τ f) * z' ^ e / f) * s 0 ^ e = _
  rw [map_div₀, map_mul, map_pow, mul_pow]
  ring

theorem truncatedUnitSeries_sub_one_mem_maximalIdeal (H : RadiusHypotheses A z') {f : L} (hf : (f : Ω) ≠ 0) (N : ℕ) :
    truncatedUnitSeries H hf N - MvPolynomial.C 1 ∈ Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) L) (Desingularization.restrict (normValuation Ω) L).integer 1 := by
  have hf' : f ≠ 0 := fun h => hf (by rw [h]; rfl)
  have h0 : (⟨_, coeff_toPowerSeries_mul_pow_div_mem_integer H hf 0⟩ : (Desingularization.restrict (normValuation Ω) L).integer) = 1 := by
    apply Subtype.ext
    change PowerSeries.coeff 0 (A.τ f) * z' ^ 0 / f = 1
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, A.τ0, pow_zero, mul_one, div_self hf']
  rw [truncatedUnitSeries, Finset.sum_range_succ', h0, pow_zero, mul_one, add_sub_cancel_right]
  refine Ideal.sum_mem _ fun e _ => Ideal.mul_mem_right _ _ (EquivariantActions.ActionExtension.C_mem_maximalIdealMvPolynomial _ ?_)
  rw [restrict_normValuation_apply]
  change ‖((PowerSeries.coeff (e + 1) (A.τ f) * z' ^ (e + 1) / f : L) : Ω)‖₊ < 1
  have h1 : ‖((PowerSeries.coeff (e + 1) (A.τ f) * z' ^ (e + 1) / f : L) : Ω)‖ < 1 := by
    rw [IntermediateField.coe_div, MulMemClass.coe_mul, norm_div, norm_mul, SubmonoidClass.coe_pow,
      norm_pow, div_lt_one (norm_pos_iff.2 hf)]
    exact norm_coeff_mul_pow_lt H f hf (e + 1) (Nat.succ_pos e)
  exact_mod_cast h1

variable [CompleteSpace Ω]

theorem norm_termSeries_sub_sum_seriesTerm_lt (H : RadiusHypotheses A z') {P : L →ₐ[k] Ω} (hP : IsOverValuation (normValuation Ω) P) {x : Ω} (hx : ‖x‖ ≤ ‖(z' : Ω)‖)
    {f : L} (hn : TermsTendstoZero A P x f) (N : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hN : ∀ e, N < e → ‖A.coeff e f‖ * ‖(z' : Ω)‖ ^ e < ε) :
    ‖termSeries A P x f - ∑ e ∈ Finset.range (N + 1), seriesTerm A P x f e‖ < ε := by
  have hs := summable_of_tendsto_zero hn
  rw [termSeries, ← hs.sum_add_tsum_nat_add (N + 1), add_sub_cancel_left]
  refine norm_tsum_lt_of_tendsto_zero hε (hn.comp (tendsto_add_atTop_nat (N + 1))) fun e => ?_
  exact lt_of_le_of_lt (norm_seriesTerm_le hP hx f (e + (N + 1))) (hN _ (by omega))

theorem norm_pointAction_sub_mul_truncatedUnitSeries_lt (H : RadiusHypotheses A z') {P : L →ₐ[k] Ω} (hP : IsOverValuation (normValuation Ω) P) {s : Fin 1 → Ω} (hs : ‖s 0‖ ≤ 1)
    {f : L} (hfS : MemCoordinateRing A f) (hf : (f : Ω) ≠ 0) (N : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hN : ∀ e, N < e → ‖A.coeff e f‖ * ‖(z' : Ω)‖ ^ e < ε) :
    ‖pointAction H P s f - P f * Desingularization.HenselianFunctions.evalPoint (restrictPoint P (Desingularization.restrict (normValuation Ω) L).integer) s (truncatedUnitSeries H hf N)‖ < ε := by
  have hPf : P f ≠ 0 := by
    intro h
    have h2 := norm_map_of_isOverValuation hP f
    rw [h, norm_zero] at h2
    exact hf (norm_eq_zero.1 h2.symm)
  rw [evalPoint_truncatedUnitSeries, mul_div_cancel₀ _ hPf, pointAction_eq_seriesAlgHom H hP hs, seriesAlgHom_eq_termSeries H P hP _ _ hfS]
  exact norm_termSeries_sub_sum_seriesTerm_lt H hP (norm_map_mul_le hP hs) (termsTendstoZero_of_mem_localSubalgebra H hP (norm_map_mul_le hP hs) hfS) N hε hN

theorem exists_norm_coeff_mul_norm_pow_lt (H : RadiusHypotheses A z') {f : L} (hfS : MemCoordinateRing A f) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ e, N < e → ‖A.coeff e f‖ * ‖(z' : Ω)‖ ^ e < ε := by
  have h1 := (H.nul f hfS).eventually (gt_mem_nhds hε)
  obtain ⟨N, hN⟩ := eventually_atTop.1 h1
  exact ⟨N, fun e he => hN e he.le⟩

theorem norm_pointAction (H : RadiusHypotheses A z') {P : L →ₐ[k] Ω} (hP : IsOverValuation (normValuation Ω) P) {s : Fin 1 → Ω} (hs : ∀ i, ‖s i‖ ≤ 1)
    (y : L) : ‖pointAction H P s y‖ = ‖(y : Ω)‖ := by
  by_cases hy : y = 0
  · rw [hy, map_zero, norm_zero, ZeroMemClass.coe_zero, norm_zero]
  · rw [← norm_map_of_isOverValuation hP y]
    exact norm_eq_of_norm_sub_lt (norm_pointAction_sub_lt H hP hs hy)

end HenselianPresentation

end Desingularization.SemistableReduction.FormalFlows
