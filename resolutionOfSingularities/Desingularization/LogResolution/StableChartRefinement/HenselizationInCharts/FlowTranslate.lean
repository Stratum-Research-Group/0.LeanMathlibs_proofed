import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.TranslationEvaluation
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
namespace RingAlphaBetaBallCriterion
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  [CompleteSpace Ω]
variable {L : IntermediateField k Ω} (A : PowerSeriesFlow L) (C : ValuationChart (normValuation Ω) L) (z : C.R)
  (hα : ScaledCoeffsMemCenterRing A C (z : Ω)) {π : C.R →ₐ[k] Ω} {c : Ω}

theorem isInUnitBall_translateAlgHom (hπ : IsInUnitBall C.R C.x π) (hc : ‖c‖ < 1) :
    IsInUnitBall C.R C.x (translateAlgHom A C z hα hπ hc) := by
  obtain ⟨θ, hθ1, hθ⟩ := hπ.1
  refine ⟨⟨max ‖c‖ θ, max_lt hc hθ1, fun f => ?_⟩, fun i f hf => ?_⟩
  · rw [translateAlgHom_apply]
    have h1 := norm_translateEval_sub_le A C z hα hπ hc f
    have h2 : ‖π f - f‖ ≤ θ := hθ f
    have hsplit : translateEval A C z hα (π := π) (c := c) f - f
        = (translateEval A C z hα (π := π) (c := c) f - π f) + (π f - f) := by ring
    rw [hsplit]
    exact le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le_max h1 h2)
  · obtain ⟨hx1, hx2⟩ := norm_sub_lt_and_norm_eq_of_monomialCoords C hπ i f hf
    have hpos : 0 < ‖(f : Ω)‖ := lt_of_le_of_lt (norm_nonneg _) hx1
    have hf0 : (f : Ω) ≠ 0 := norm_pos_iff.1 hpos
    rw [translateAlgHom_apply, ← hf]
    let t : ℕ → C.R := fun e => ⟨(z : Ω) ^ e * A.coeff e (toFieldElem C f) / C.x i, hα.2 i (toFieldElem C f) hf e⟩
    have ht : ∀ e, scaledCoeff A C z hα e f = f * t e := by
      intro e
      apply Subtype.ext
      rw [coe_scaledCoeff, Subalgebra.coe_mul]
      show _ = (f : Ω) * ((z : Ω) ^ e * A.coeff e (toFieldElem C f) / C.x i)
      rw [← hf, mul_div_cancel₀ _ hf0]
    have hsum : translateEval A C z hα (π := π) (c := c) f - π f
        = π f * ∑' e, π (t (e + 1)) * c ^ (e + 1) := by
      rw [translateEval_sub_eq_tsum A C z hα hπ hc, ← tsum_mul_left]
      congr 1
      ext e
      rw [ht, map_mul]
      ring
    have h1 : ‖translateEval A C z hα (π := π) (c := c) f - π f‖ < ‖(f : Ω)‖ := by
      rw [hsum, norm_mul, hx2]
      have htail := norm_tsum_tail_le (fun e => π (t e)) (fun e => norm_apply_le_one_of_isInUnitBall C hπ _) hc
      calc ‖(f : Ω)‖ * ‖∑' e, π (t (e + 1)) * c ^ (e + 1)‖ ≤ ‖(f : Ω)‖ * ‖c‖ := by gcongr
        _ < ‖(f : Ω)‖ * 1 := by gcongr
        _ = ‖(f : Ω)‖ := mul_one _
    have hsplit : translateEval A C z hα (π := π) (c := c) f - f
        = (translateEval A C z hα (π := π) (c := c) f - π f) + (π f - f) := by ring
    rw [hsplit]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h1 hx1)

theorem isFlowTranslate_translateAlgHom (hπ : IsInUnitBall C.R C.x π) (hc : ‖c‖ < 1) (Z : Set Ω)
    (hZ : ∀ y ∈ Z, ∃ f : L, (f : Ω) = y ∧ A.τ f = PowerSeries.C f ∧ y ∈ C.R)
    (hSg : (A.Sg : Set Ω) ⊆ C.R) :
    IsFlowTranslate k Ω A z c Z π (translateAlgHom A C z hα hπ hc) := by
  refine ⟨fun f hfZ => ?_, fun f f' hf hff' => ?_⟩
  · obtain ⟨g, hg, hτ, -⟩ := hZ f hfZ
    have hgf : toFieldElem C f = g := Subtype.ext hg.symm
    rw [translateAlgHom_apply]
    refine translateEval_eq_of_scaledCoeff_eq_zero A C z hα f (fun e he => ?_)
    apply Subtype.ext
    rw [coe_scaledCoeff, hgf, coeff_of_eq_C A e g hτ, if_neg he, mul_zero]
    rfl
  · let co : ℕ → C.R := fun e => ⟨A.coeff e f, hSg (A.Sg_co f e hf)⟩
    refine ⟨co, fun e => rfl, ?_⟩
    have hfL : toFieldElem C f' = f := Subtype.ext hff'.symm
    have hz : ∀ e, scaledCoeff A C z hα e f' = z ^ e * co e := by
      intro e
      apply Subtype.ext
      rw [coe_scaledCoeff, hfL]
      push_cast
      rfl
    have heq : (fun e => π (co e) * (π z * c) ^ e) = fun e => π (scaledCoeff A C z hα e f') * c ^ e := by
      ext e
      rw [hz, map_mul, map_pow]
      ring
    rw [heq, translateAlgHom_apply]
    exact (summable_scaledCoeff_mul_pow A C z hα hπ hc f').hasSum

theorem exists_isFlowTranslate_of_scaledCoeffsMemCenterRing (Z : Set Ω) (hSg : (A.Sg : Set Ω) ⊆ C.R)
    (hZ : ∀ y ∈ Z, ∃ f : L, (f : Ω) = y ∧ A.τ f = PowerSeries.C f ∧ y ∈ C.R) :
    ScaledCoeffsMemCenterRing A C (z : Ω) → ∀ π, IsInUnitBall C.R C.x π → ∀ c : Ω, ‖c‖ < 1 →
      ∃ π', IsInUnitBall C.R C.x π' ∧ IsFlowTranslate k Ω A z c Z π π' :=
  fun hα _ hπ _ hc =>
    ⟨translateAlgHom A C z hα hπ hc, isInUnitBall_translateAlgHom A C z hα hπ hc, isFlowTranslate_translateAlgHom A C z hα hπ hc Z hZ hSg⟩

end RingAlphaBetaBallCriterion
end Desingularization.LogResolution.FormalFlows
