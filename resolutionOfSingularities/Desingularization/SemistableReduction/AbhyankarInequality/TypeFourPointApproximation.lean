import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.AbhyankarInequality.TypeFourPoint
open IntermediateField Polynomial
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.ImmediateExtensions.HenselizationClosure
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

section
variable (Cf : IntermediateField k Ω) [IsAlgClosed Cf] {T : Ω}

theorem exists_polynomial_approx_of_mem_henselization (hT : IsTypeFourPoint w Cf T) (a : Ω) (ha : a ∈ Desingularization.henselization w (Cf ⊔ k⟮T⟯)) (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ G : Polynomial Ω, (∀ i, G.coeff i ∈ Cf) ∧ w (a - G.eval T) < ε := by
  obtain ⟨h, hh, hah⟩ := ha.2 ε hε
  suffices H : ∃ G₀ : Cf[X], w (h - aeval T G₀) < ε by
    obtain ⟨G₀, hG₀⟩ := H
    refine ⟨G₀.map (algebraMap Cf Ω), fun i => by rw [coeff_map]; exact (G₀.coeff i).2, ?_⟩
    rw [eval_map_algebraMap, show a - aeval T G₀ = (a - h) + (h - aeval T G₀) by ring]
    exact w.map_add_lt hah hG₀
  rcases eq_or_ne h 0 with rfl | hh0
  · exact ⟨0, by simpa using hε⟩
  have hwh : 0 < w h := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hh0)
  have hwh' := hwh.ne'
  obtain ⟨δ₀, hδ₀, hδ₀h⟩ : ∃ δ₀ : ℝ≥0, 0 < δ₀ ∧ δ₀ * w h < ε := by
    refine ⟨ε / (2 * w h), by positivity, ?_⟩
    calc ε / (2 * w h) * w h = ε / 2 := by field_simp
      _ < ε := half_lt_self hε
  set δ := min δ₀ 1 with hδdef
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδpos : 0 < δ := lt_min hδ₀ one_pos
  let M : Ω → Prop := fun x => ∃ G₀ : Cf[X], w (x - aeval T G₀) ≤ δ * w x
  have hM : M h := by
    refine mem_sup_adjoin_induction Cf T M (fun c hc => ⟨Polynomial.C ⟨c, hc⟩, by simp⟩) ?_
      (fun c hc => ⟨X - Polynomial.C ⟨c, hc⟩, by simp⟩) ?_ h hh
    · rintro x y ⟨Gx, hx⟩ ⟨Gy, hy⟩
      exact ⟨Gx * Gy, by rw [map_mul]; exact valuation_mul_sub_mul_le hδ1 hx hy⟩
    · intro τ hτ
      obtain ⟨c, hc, hcτ⟩ := HenselizationClosureDistance.exists_valuation_sub_lt_of_infDist_lt w T Cf (infDist_lt_valuation_sub_of_isTypeFourPoint Cf hT hτ)
      exact exists_polynomial_approx_inv_sub Cf hτ hc hcτ hδpos
  obtain ⟨G₀, hG₀⟩ := hM
  refine ⟨G₀, hG₀.trans_lt (lt_of_le_of_lt ?_ hδ₀h)⟩
  gcongr; exact min_le_left _ _

theorem exists_valuation_sub_lt_of_mem_henselization (hT : IsTypeFourPoint w Cf T) (a : Ω) (ha : a ∈ Desingularization.henselization w (Cf ⊔ k⟮T⟯)) (ha0 : a ≠ 0) :
    ∃ c ∈ Cf, w (a - c) < w a := by
  have hwa : 0 < w a := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 ha0)
  obtain ⟨G, hGc, hG⟩ := exists_polynomial_approx_of_mem_henselization Cf hT a ha _ hwa
  have hGT : w (G.eval T) = w a := w.map_eq_of_sub_lt (by rw [w.map_sub_swap]; exact hG)
  have hG0 : G ≠ 0 := by
    rintro rfl; rw [eval_zero, map_zero] at hGT; exact hwa.ne' hGT.symm
  obtain ⟨s, hs, hsc⟩ := exists_radius_valuation_eval_sub_lt Cf hT G hG0 hGc
  obtain ⟨c, hc, hcs⟩ := HenselizationClosureDistance.exists_valuation_sub_lt_of_infDist_lt w T Cf hs
  refine ⟨G.eval c, ?_, ?_⟩
  · obtain ⟨G₀, rfl⟩ := exists_map_eq_of_coeff_mem Cf G hGc
    rw [eval_map_algebraMap, show c = algebraMap Cf Ω ⟨c, hc⟩ from rfl,
      aeval_algebraMap_apply_eq_algebraMap_eval]
    exact (G₀.eval _).2
  · rw [show a - G.eval c = (a - G.eval T) + (G.eval T - G.eval c) by ring]
    refine w.map_add_lt hG ?_
    rw [w.map_sub_swap, ← hGT]
    exact hsc c hc hcs

end

end Desingularization.SemistableReduction.ImmediateExtensions.HenselizationClosure

namespace Desingularization.SemistableReduction.ImmediateExtensions

theorem typeFourPointApprox_of_isTrivialOnBase {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω]
    [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0} (_hw : IsTrivialOnBase k Ω w) : TypeFourPointApprox k Ω w := by
  intro Cf T hC hT
  have := hC
  exact ⟨fun s hs => HenselizationClosureDistance.exists_valuation_sub_lt_of_infDist_lt w T Cf hs,
    fun G hG0 hG => HenselizationClosure.exists_radius_valuation_eval_sub_lt Cf hT G hG0 hG,
    fun a ha ε hε => HenselizationClosure.exists_polynomial_approx_of_mem_henselization Cf hT a ha ε hε,
    fun a ha ha0 => HenselizationClosure.exists_valuation_sub_lt_of_mem_henselization Cf hT a ha ha0⟩

end Desingularization.SemistableReduction.ImmediateExtensions
