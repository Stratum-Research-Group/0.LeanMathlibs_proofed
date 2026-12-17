import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.MovedSeries
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace FlowRingFormIffBallForm
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  [CompleteSpace Ω]
variable {L : IntermediateField k Ω} (A : FormalFlow L) (C : ValuationChart (normValuation Ω) L) (z : C.R)
  (hα : FlowCoeffsIntegral A C (z : Ω)) {π : C.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω} {c : Ω}

theorem isInUnitBall_movedPointHom (hπ : IsInUnitBall (normValuation Ω) C.R C.x π) (hc : ‖c‖ < 1) :
    IsInUnitBall (normValuation Ω) C.R C.x (movedPointHom A C z hα hπ hc) := by
  refine ⟨fun f => ?_, fun i f hf => ?_⟩
  · rw [normValuation_lt_one_iff, movedPointHom_apply]
    have h1 := norm_movedSeries_sub_le A C z hα hπ hc f
    have h2 : ‖π f - f‖ < 1 := (normValuation_lt_one_iff _).1 (hπ.1 f)
    have : movedSeries A C z hα (π := π) (c := c) f - f
        = (movedSeries A C z hα (π := π) (c := c) f - π f) + (π f - f) := by ring
    rw [this]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt (lt_of_le_of_lt h1 hc) h2)
  · obtain ⟨hx1, hx2⟩ := norm_sub_lt_and_norm_apply_eq_boundaryCoord C hπ i f hf
    have hpos : 0 < ‖(f : Ω)‖ := lt_of_le_of_lt (norm_nonneg _) hx1
    have hf0 : (f : Ω) ≠ 0 := norm_pos_iff.1 hpos
    rw [normValuation_lt_iff, movedPointHom_apply, ← hf]
    let t : ℕ → C.R := fun e =>
      ⟨(z : Ω) ^ e * A.coeff e (toField C f) / C.x i, hα.2 i (toField C f) hf e⟩
    have ht : ∀ e, scaledCoeff A C z hα e f = f * t e := by
      intro e
      apply Subtype.ext
      rw [coe_scaledCoeff, Subalgebra.coe_mul]
      show _ = (f : Ω) * ((z : Ω) ^ e * A.coeff e (toField C f) / C.x i)
      rw [← hf, mul_div_cancel₀ _ hf0]
    have hsum : movedSeries A C z hα (π := π) (c := c) f - π f
        = π f * ∑' e, π (t (e + 1)) * c ^ (e + 1) := by
      rw [movedSeries_sub_eq_tsum A C z hα hπ hc, ← tsum_mul_left]
      congr 1
      ext e
      rw [ht, map_mul]
      ring
    have h1 : ‖movedSeries A C z hα (π := π) (c := c) f - π f‖ < ‖(f : Ω)‖ := by
      rw [hsum, norm_mul, hx2]
      have := norm_tsum_succ_mul_pow_le (fun e => π (t e)) (fun e => norm_le_one_of_isInUnitBall C hπ _) hc
      calc ‖(f : Ω)‖ * ‖∑' e, π (t (e + 1)) * c ^ (e + 1)‖ ≤ ‖(f : Ω)‖ * ‖c‖ := by gcongr
        _ < ‖(f : Ω)‖ * 1 := by gcongr
        _ = ‖(f : Ω)‖ := mul_one _
    have : movedSeries A C z hα (π := π) (c := c) f - f
        = (movedSeries A C z hα (π := π) (c := c) f - π f) + (π f - f) := by ring
    rw [this]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h1 hx1)

theorem isFlowTranslate_movedPointHom (hπ : IsInUnitBall (normValuation Ω) C.R C.x π) (hc : ‖c‖ < 1) (Z : Set Ω)
    (hZ : ∀ y ∈ Z, ∃ f : L, (f : Ω) = y ∧ A.τ f = PowerSeries.C f ∧ y ∈ C.R)
    (hSg : (A.Sg : Set Ω) ⊆ C.R) :
    IsFlowTranslate k Ω A z c Z π (movedPointHom A C z hα hπ hc) := by
  refine ⟨fun f hfZ => ?_, fun f f' hf hff' => ?_⟩
  · obtain ⟨g, hg, hτ, -⟩ := hZ f hfZ
    have hgf : toField C f = g := Subtype.ext hg.symm
    rw [movedPointHom_apply]
    refine movedSeries_eq_of_scaledCoeff_eq_zero A C z hα f (fun e he => ?_)
    apply Subtype.ext
    rw [coe_scaledCoeff, hgf, coeff_of_toPowerSeries_eq_C A e g hτ, if_neg he, mul_zero]
    rfl
  · let co : ℕ → C.R := fun e => ⟨A.coeff e f, hSg (A.Sg_co f e hf)⟩
    refine ⟨co, fun e => rfl, ?_⟩
    have hfL : toField C f' = f := Subtype.ext hff'.symm
    have hz : ∀ e, scaledCoeff A C z hα e f' = z ^ e * co e := by
      intro e
      apply Subtype.ext
      rw [coe_scaledCoeff, hfL]
      push_cast
      rfl
    have heq : (fun e => π (co e) * (π z * c) ^ e)
        = fun e => π (scaledCoeff A C z hα e f') * c ^ e := by
      ext e
      rw [hz, map_mul, map_pow]
      ring
    rw [heq, movedPointHom_apply]
    exact (summable_scaledCoeff_mul_pow A C z hα hπ hc f').hasSum

theorem exists_isFlowTranslate_of_flowCoeffsIntegral (Z : Set Ω) (hSg : (A.Sg : Set Ω) ⊆ C.R)
    (hZ : ∀ y ∈ Z, ∃ f : L, (f : Ω) = y ∧ A.τ f = PowerSeries.C f ∧ y ∈ C.R) :
    FlowCoeffsIntegral A C (z : Ω) → ∀ π, IsInUnitBall (normValuation Ω) C.R C.x π → ∀ c : Ω, ‖c‖ < 1 →
      ∃ π', IsInUnitBall (normValuation Ω) C.R C.x π' ∧ IsFlowTranslate k Ω A z c Z π π' :=
  fun hα _ hπ _ hc =>
    ⟨movedPointHom A C z hα hπ hc, isInUnitBall_movedPointHom A C z hα hπ hc, isFlowTranslate_movedPointHom A C z hα hπ hc Z hZ hSg⟩

end FlowRingFormIffBallForm
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
