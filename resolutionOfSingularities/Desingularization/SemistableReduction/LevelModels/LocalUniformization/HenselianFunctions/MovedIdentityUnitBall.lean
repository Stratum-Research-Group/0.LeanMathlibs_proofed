import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.MovedIdentitySeries
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.UnitBallPoints
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace FlowRingFormIffBallForm
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  [CompleteSpace Ω]
variable {L : IntermediateField k Ω} (A : FormalFlow L) (C : ValuationChart (normValuation Ω) L) (z : C.R)
  (hα : FlowCoeffsIntegral A C (z : Ω)) {c : Ω}

theorem isInUnitBall_movedIdentityHom (hnull : ∀ f : C.R, TendsToZero (fun e => (scaledCoeff A C z hα e f : Ω))) (hc : ‖c‖ = 1)
    (hβ : ¬ HasUnitFlowCoeff A C (z : Ω)) : IsInUnitBall (normValuation Ω) C.R C.x (movedIdentityHom A C z hα hnull hc.le) := by
  refine ⟨fun f => ?_, fun i f hf => ?_⟩
  · rw [normValuation_lt_one_iff, movedIdentityHom_apply]
    have hlt : ∀ e, 0 < e → ‖(scaledCoeff A C z hα e f : Ω)‖ < 1 := fun e he =>
      lt_of_le_of_ne (norm_le_one_of_mem_ring C (scaledCoeff A C z hα e f).2)
        (fun h => hβ ⟨toField C f, e, he, Or.inl ⟨f.2, h⟩⟩)
    obtain ⟨B, -, hB1, hB⟩ := exists_bound_lt_one_of_tendsToZero _ (hnull f) hlt
    have hs := summable_mul_pow_of_tendsToZero _ (hnull f) c hc.le
    unfold movedIdentitySeries
    rw [hs.tsum_eq_zero_add, scaledCoeff_zero_apply, pow_zero, mul_one, add_sub_cancel_left]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
      (le_trans (norm_nonneg _) (hB 1 one_pos)) (fun e => ?_)) hB1
    rw [norm_mul, norm_pow, hc, one_pow, mul_one]; exact hB _ (Nat.succ_pos e)
  · rw [normValuation_lt_iff, movedIdentityHom_apply, ← hf]
    have hx0 : (f : Ω) ≠ 0 := by rw [hf]; exact C.valIndep.1 i
    have hxpos : 0 < ‖(f : Ω)‖ := norm_pos_iff.2 hx0
    let q : ℕ → Ω := fun e => (scaledCoeff A C z hα e f : Ω) / f
    have hq : ∀ e, (scaledCoeff A C z hα e f : Ω) = f * q e := fun e => by
      simp only [q]; field_simp
    have hqnull : TendsToZero q := by
      intro ε hε
      obtain ⟨N, hN⟩ := hnull f (ε * ‖(f : Ω)‖) (mul_pos hε hxpos)
      refine ⟨N, fun e he => ?_⟩
      simp only [q, norm_div]
      rw [div_le_iff₀ hxpos]; exact hN e he
    have hqlt : ∀ e, 0 < e → ‖q e‖ < 1 := fun e he => by
      have hmem : (z : Ω) ^ e * A.coeff e (toField C f) / C.x i ∈ C.R := hα.2 i (toField C f) hf e
      have heq : q e = (z : Ω) ^ e * A.coeff e (toField C f) / C.x i := by simp only [q, coe_scaledCoeff, hf]
      rw [heq]
      exact lt_of_le_of_ne (norm_le_one_of_mem_ring C hmem) (fun h => hβ ⟨toField C f, e, he, Or.inr ⟨i, hf, h⟩⟩)
    obtain ⟨B, -, hB1, hB⟩ := exists_bound_lt_one_of_tendsToZero _ hqnull hqlt
    have hs := summable_mul_pow_of_tendsToZero _ (hnull f) c hc.le
    have hsq := summable_mul_pow_of_tendsToZero _ hqnull c hc.le
    unfold movedIdentitySeries
    rw [hs.tsum_eq_zero_add, scaledCoeff_zero_apply, pow_zero, mul_one, add_sub_cancel_left]
    have : (∑' e, (scaledCoeff A C z hα (e + 1) f : Ω) * c ^ (e + 1)) =
        f * ∑' e, q (e + 1) * c ^ (e + 1) := by
      rw [← tsum_mul_left]; congr 1; ext e; rw [hq]; ring
    rw [this, norm_mul]
    have hle : ‖∑' e, q (e + 1) * c ^ (e + 1)‖ ≤ B :=
      IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (le_trans (norm_nonneg _) (hB 1 one_pos))
        (fun e => by rw [norm_mul, norm_pow, hc, one_pow, mul_one]; exact hB _ (Nat.succ_pos e))
    calc ‖(f : Ω)‖ * ‖∑' e, q (e + 1) * c ^ (e + 1)‖ ≤ ‖(f : Ω)‖ * B := by gcongr
      _ < ‖(f : Ω)‖ * 1 := by gcongr
      _ = ‖(f : Ω)‖ := mul_one _

theorem isFlowTranslate_movedIdentityHom (hnull : ∀ f : C.R, TendsToZero (fun e => (scaledCoeff A C z hα e f : Ω))) (hc : ‖c‖ ≤ 1)
    (Z : Set Ω)
    (hZ : ∀ y ∈ Z, ∃ f : L, (f : Ω) = y ∧ A.τ f = PowerSeries.C f ∧ y ∈ C.R)
    (hSg : (A.Sg : Set Ω) ⊆ C.R) :
    IsFlowTranslate k Ω A z c Z C.R.val (movedIdentityHom A C z hα hnull hc) := by
  refine ⟨fun f hfZ => ?_, fun f f' hf hff' => ?_⟩
  · obtain ⟨g, hg, hτ, -⟩ := hZ f hfZ
    have hgf : toField C f = g := Subtype.ext hg.symm
    rw [movedIdentityHom_apply]
    refine movedIdentitySeries_eq_self_of_scaledCoeff_eq_zero A C z hα f (fun e he => ?_)
    apply Subtype.ext
    rw [coe_scaledCoeff, hgf, coeff_of_toPowerSeries_eq_C A e g hτ, if_neg he, mul_zero]; rfl
  · let co : ℕ → C.R := fun e => ⟨A.coeff e f, hSg (A.Sg_co f e hf)⟩
    refine ⟨co, fun e => rfl, ?_⟩
    have hfL : toField C f' = f := Subtype.ext hff'.symm
    have heq : (fun e => C.R.val (co e) * (C.R.val z * c) ^ e) =
        fun e => (scaledCoeff A C z hα e f' : Ω) * c ^ e := by
      ext e; rw [coe_scaledCoeff, hfL]; simp only [Subalgebra.coe_val, co]; ring
    rw [heq, movedIdentityHom_apply]
    exact (summable_mul_pow_of_tendsToZero _ (hnull f') c hc).hasSum

end FlowRingFormIffBallForm
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
