import Desingularization.SemistableReduction.StableCharts.BallMove
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace ScaledCoeffsInChartIffBall
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  [CompleteSpace Ω]
variable {L : IntermediateField k Ω} (A : FormalFlow L) (C : MonomialChart (normValuation Ω) L) (z : C.R)
  (hα : ScaledCoeffsInChart A C (z : Ω)) {π : C.R →ₐ[k] Ω} {c : Ω}

theorem moveAlgHom_inUnitBall (hπ : InUnitBall (normValuation Ω) C.R C.x π) (hc : ‖c‖ < 1) :
    InUnitBall (normValuation Ω) C.R C.x (moveAlgHom A C z hα hπ hc) := by
  refine ⟨fun f => ?_, fun i f hf => ?_⟩
  · rw [normValuation_lt_one_iff, moveAlgHom_apply]
    have h1 := norm_moveApply_sub_le A C z hα hπ hc f
    have h2 : ‖π f - f‖ < 1 := (normValuation_lt_one_iff _).1 (hπ.1 f)
    have : moveApply A C z hα (π := π) (c := c) f - f = (moveApply A C z hα (π := π) (c := c) f - π f) + (π f - f) := by ring
    rw [this]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (lt_of_le_of_lt h1 hc) h2)
  · obtain ⟨hx1, hx2⟩ := norm_sub_lt_and_norm_eq_of_inUnitBall C hπ i f hf
    have hpos : 0 < ‖(f : Ω)‖ := lt_of_le_of_lt (norm_nonneg _) hx1
    have hf0 : (f : Ω) ≠ 0 := norm_pos_iff.1 hpos
    rw [normValuation_lt_iff, moveAlgHom_apply, ← hf]
    let t : ℕ → C.R := fun e => ⟨(z : Ω) ^ e * A.coeff e (toIntermediateField C f) / C.x i, hα.2 i (toIntermediateField C f) hf e⟩
    have ht : ∀ e, scaledCoeff A C z hα e f = f * t e := by
      intro e; apply Subtype.ext
      rw [coe_scaledCoeff, Subalgebra.coe_mul]
      show _ = (f : Ω) * ((z : Ω) ^ e * A.coeff e (toIntermediateField C f) / C.x i)
      rw [← hf, mul_div_cancel₀ _ hf0]
    have hsum : moveApply A C z hα (π := π) (c := c) f - π f = π f * ∑' e, π (t (e + 1)) * c ^ (e + 1) := by
      rw [moveApply_sub_eq_tsum A C z hα hπ hc, ← tsum_mul_left]
      congr 1; ext e; rw [ht, map_mul]; ring
    have h1 : ‖moveApply A C z hα (π := π) (c := c) f - π f‖ < ‖(f : Ω)‖ := by
      rw [hsum, norm_mul, hx2]
      have := norm_tsum_succ_mul_pow_le (fun e => π (t e)) (fun e => norm_apply_le_one_of_inUnitBall C hπ _) hc
      calc ‖(f : Ω)‖ * ‖∑' e, π (t (e + 1)) * c ^ (e + 1)‖ ≤ ‖(f : Ω)‖ * ‖c‖ := by gcongr
        _ < ‖(f : Ω)‖ * 1 := by gcongr
        _ = ‖(f : Ω)‖ := mul_one _
    have : moveApply A C z hα (π := π) (c := c) f - f = (moveApply A C z hα (π := π) (c := c) f - π f) + (π f - f) := by ring
    rw [this]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h1 hx1)

theorem isFlowTranslate_moveAlgHom (hπ : InUnitBall (normValuation Ω) C.R C.x π) (hc : ‖c‖ < 1) (Z : Set Ω)
    (hZ : ∀ y ∈ Z, ∃ f : L, (f : Ω) = y ∧ A.τ f = PowerSeries.C f ∧ y ∈ C.R)
    (hSg : (A.Sg : Set Ω) ⊆ C.R) :
    IsFlowTranslate k Ω A z c Z π (moveAlgHom A C z hα hπ hc) := by
  refine ⟨fun f hfZ => ?_, fun f f' hf hff' => ?_⟩
  · obtain ⟨g, hg, hτ, -⟩ := hZ f hfZ
    have hgf : toIntermediateField C f = g := Subtype.ext hg.symm
    rw [moveAlgHom_apply]
    refine moveApply_eq_of_scaledCoeff_eq_zero A C z hα f (fun e he => ?_)
    apply Subtype.ext
    rw [coe_scaledCoeff, hgf, coeff_of_toPowerSeries_eq_C A e g hτ, if_neg he, mul_zero]; rfl
  · let co : ℕ → C.R := fun e => ⟨A.coeff e f, hSg (A.Sg_co f e hf)⟩
    refine ⟨co, fun e => rfl, ?_⟩
    have hfL : toIntermediateField C f' = f := Subtype.ext hff'.symm
    have hz : ∀ e, scaledCoeff A C z hα e f' = z ^ e * co e := by
      intro e; apply Subtype.ext
      rw [coe_scaledCoeff, hfL]; push_cast; rfl
    have heq : (fun e => π (co e) * (π z * c) ^ e) = fun e => π (scaledCoeff A C z hα e f') * c ^ e := by
      ext e; rw [hz, map_mul, map_pow]; ring
    rw [heq, moveAlgHom_apply]
    exact (summable_scaledCoeff_mul_pow A C z hα hπ hc f').hasSum

theorem exists_isFlowTranslate_of_scaledCoeffsInChart (Z : Set Ω) (hSg : (A.Sg : Set Ω) ⊆ C.R)
    (hZ : ∀ y ∈ Z, ∃ f : L, (f : Ω) = y ∧ A.τ f = PowerSeries.C f ∧ y ∈ C.R) :
    ScaledCoeffsInChart A C (z : Ω) → ∀ π, InUnitBall (normValuation Ω) C.R C.x π → ∀ c : Ω, ‖c‖ < 1 →
      ∃ π', InUnitBall (normValuation Ω) C.R C.x π' ∧ IsFlowTranslate k Ω A z c Z π π' :=
  fun hα _ hπ _ hc => ⟨moveAlgHom A C z hα hπ hc, moveAlgHom_inUnitBall A C z hα hπ hc, isFlowTranslate_moveAlgHom A C z hα hπ hc Z hZ hSg⟩

end ScaledCoeffsInChartIffBall
end Desingularization.SemistableReduction.FormalFlows
