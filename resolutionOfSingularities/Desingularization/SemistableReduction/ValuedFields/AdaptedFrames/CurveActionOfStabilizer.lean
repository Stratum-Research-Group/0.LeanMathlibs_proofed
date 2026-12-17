import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.CoefficientEstimates
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame

open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AnalyticFrame.CorrectionMatrix

theorem curveActionDataOfEquivariant_of_betaStabilizer {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hBS : betaStabilizer k p) (hR : CoordinateRepresentation.{u}) (hU : unwoundFrameMatrix.{u} p) (hUU : HullDynamics.unitSubgroup.{u} p) (hT : HullDynamics.taylorExpansion.{u} p) :
    curveActionDataOfEquivariant k p := by
  intro K P _ _ _ _ _ _ v η j U hv ⟨B⟩
  have := charP_residueField (p := p) U.K'
  obtain ⟨N, hN⟩ := hU (residue U.K') U.M (residueSubstitution B) (seriesMap_isUpperTriangular B) (seriesMap_zero B) (seriesMap_iterate B)
  obtain ⟨ιm, hιm, c₀, hc0, hc1, hnear⟩ := exists_embedding B hUU hT N
  have hι : ∀ o : stalk U.K', ∃ y ∈ coefficientSeries B N, ‖stalkInclusion U.K' o - y‖ < 1 := fun o => by
    refine ⟨ιm o, hιm o, ?_⟩
    rw [← norm_neg, neg_sub]
    exact lt_of_le_of_lt (hnear o) (lt_of_le_of_lt
      (mul_le_of_le_one_right hc0 (mem_integers.1 o.2)) hc1)
  have hq0 : p ^ N ≠ 0 := (pow_pos (Fact.out : p.Prime).pos N).ne'
  have hint : ∀ a, ∃ f : Polynomial P, f.Monic ∧ (∀ i, f.coeff i ∈ coefficientSeries B N ∧ ‖f.coeff i‖ ≤ 1) ∧
      f.eval (U.x a) = 0 := by
    intro a
    refine ⟨Polynomial.X ^ p ^ N - Polynomial.C (U.x a ^ p ^ N), Polynomial.monic_X_pow_sub_C _ hq0,
      fun i => ?_, by simp⟩
    have hx : U.x a ^ p ^ N ∈ coefficientSeries B N := pow_mem_coeffClosure B N (algebraVariable U a)
    have hx1 : ‖U.x a ^ p ^ N‖ ≤ 1 := by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_approxRoot_le a)
    have ha : (if i = p ^ N then (1 : P) else 0) ∈ coefficientSeries B N ∧
        ‖(if i = p ^ N then (1 : P) else 0)‖ ≤ 1 := by
      split_ifs
      · exact ⟨one_mem _, by rw [norm_one]⟩
      · exact ⟨zero_mem _, by rw [norm_zero]; exact zero_le_one⟩
    have hb : (if i = 0 then U.x a ^ p ^ N else 0) ∈ coefficientSeries B N ∧
        ‖(if i = 0 then U.x a ^ p ^ N else 0)‖ ≤ 1 := by
      split_ifs
      · exact ⟨hx, hx1⟩
      · exact ⟨zero_mem _, by rw [norm_zero]; exact zero_le_one⟩
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    exact ⟨sub_mem ha.1 hb.1, (norm_sub_ne_of_reduction _ _).trans (max_le ha.2 hb.2)⟩
  have hact : U.ActsOn fun _ H => U.stabilizer (coefficientSeries B N) H := by
    intro h hh
    obtain ⟨H, σ, hact, hfix⟩ := B.act h hh
    exact ⟨H, σ, hact, hBS K P v η j U hv B N (coefficientSeries B N) h H σ (coe_coeffClosure B N) hh hact hfix⟩
  let G0 : CurveData U := CurveData.mk (coefficientSeries B N) (coeffClosure_le B N) (isClosed_coeffClosure B N) (algebraMap_mem_coeffClosure B N) ιm hιm
    ⟨c₀, hc1, hnear⟩ hint (coefficientBounds B N hι) (closure_eq_iff B N hι)
  exact ⟨CurveActionData.mk G0 (coeffs_nonneg B N ιm hιm hc0 hc1 hnear)
    ⟨0, fun F _ => not_isWound B hR N (hN N le_rfl) hι F⟩ hact⟩

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame
