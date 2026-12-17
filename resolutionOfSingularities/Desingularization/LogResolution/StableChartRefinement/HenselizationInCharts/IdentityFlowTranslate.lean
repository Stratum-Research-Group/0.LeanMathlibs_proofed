import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.IdentityTranslation
open IntermediateField
open scoped NNReal

universe u

namespace Desingularization.LogResolution.FormalFlows

open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization

namespace RingAlphaBetaBallCriterion

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  [CompleteSpace Ω]
variable {L : IntermediateField k Ω} (A : PowerSeriesFlow L) (C : ValuationChart (normValuation Ω) L) (z : C.R)
  (hα : ScaledCoeffsMemCenterRing A C (z : Ω)) {c : Ω}

theorem isInUnitBall_translateIdentityAlgHom (hnull : ∀ f : C.R, TendsToZero (fun e => (scaledCoeff A C z hα e f : Ω))) (hc : ‖c‖ = 1)
    (hβ : ¬ ExistsScaledCoeffNormOne A C (z : Ω)) (hU : Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.UniformlyCloseOfGroundClose k Ω (normValuation Ω)) (κ : Subfield Ω) (hG : C.IsCenterOfFiniteType κ)
    (hκ : ∀ y ∈ κ, y ∈ A.Sg) (hSg : (A.Sg : Set Ω) ⊆ C.R) (hz1 : ‖(z : Ω)‖ < 1) :
    IsInUnitBall C.R C.x (translateIdentityAlgHom A C z hα hnull hc.le) := by
  have hlink : ∀ f : C.R, (f : Ω) ∈ κ → ‖translateIdentityAlgHom A C z hα hnull hc.le f - f‖ ≤ ‖(z : Ω)‖ := by
    intro f hf
    rw [translateIdentityAlgHom_apply]
    have hs := summable_mul_pow_of_tendsToZero _ (hnull f) c hc.le
    unfold translateIdentityEval
    rw [hs.tsum_eq_zero_add, scaledCoeff_zero_eq_self, pow_zero, mul_one, add_sub_cancel_left]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg _) (fun e => ?_)
    rw [norm_mul, norm_pow, hc, one_pow, mul_one, coe_scaledCoeff, norm_mul, norm_pow, pow_succ]
    have h1 : ‖A.coeff (e + 1) (toFieldElem C f)‖ ≤ 1 := norm_le_one_of_mem_centerRing C (hSg (A.Sg_co _ _ (hκ _ hf)))
    have h2 : ‖(z : Ω)‖ ^ e ≤ 1 := pow_le_one₀ (norm_nonneg _) hz1.le
    calc ‖(z : Ω)‖ ^ e * ‖(z : Ω)‖ * ‖A.coeff (e + 1) (toFieldElem C f)‖ ≤ 1 * ‖(z : Ω)‖ * 1 := by gcongr
      _ = ‖(z : Ω)‖ := by ring
  have key : (∀ f : C.R, ‖translateIdentityAlgHom A C z hα hnull hc.le f - f‖ < 1) →
      ∃ θ : ℝ, θ < 1 ∧ ∀ f : C.R, ‖translateIdentityAlgHom A C z hα hnull hc.le f - f‖ ≤ θ := by
    intro hp
    obtain ⟨θ, hθ1, hθ⟩ := hU κ L C hG Ω (normValuation Ω) C.R.val (translateIdentityAlgHom A C z hα hnull hc.le)
      (fun f => ⟨C.valuation_le_one f.2, fun h => h⟩) (fun f => (normValuation_lt_one_iff _).2 (hp f))
      ⟨‖(z : Ω)‖₊, by exact_mod_cast hz1, fun f hf => by
        have := hlink f hf
        exact_mod_cast this⟩
    exact ⟨θ, by exact_mod_cast hθ1, fun f => by have := hθ f; exact_mod_cast this⟩
  refine ⟨key (fun f => ?_), fun i f hf => ?_⟩
  · rw [translateIdentityAlgHom_apply]
    have hlt : ∀ e, 0 < e → ‖(scaledCoeff A C z hα e f : Ω)‖ < 1 := fun e he =>
      lt_of_le_of_ne (norm_le_one_of_mem_centerRing C (scaledCoeff A C z hα e f).2)
        (fun h => hβ ⟨toFieldElem C f, e, he, Or.inl ⟨f.2, h⟩⟩)
    obtain ⟨B, -, hB1, hB⟩ := exists_norm_le_lt_one_of_tendsToZero _ (hnull f) hlt
    have hs := summable_mul_pow_of_tendsToZero _ (hnull f) c hc.le
    unfold translateIdentityEval
    rw [hs.tsum_eq_zero_add, scaledCoeff_zero_eq_self, pow_zero, mul_one, add_sub_cancel_left]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
      (le_trans (norm_nonneg _) (hB 1 one_pos)) (fun e => ?_)) hB1
    rw [norm_mul, norm_pow, hc, one_pow, mul_one]
    exact hB _ (Nat.succ_pos e)
  · rw [translateIdentityAlgHom_apply, ← hf]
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
      rw [div_le_iff₀ hxpos]
      exact hN e he
    have hqlt : ∀ e, 0 < e → ‖q e‖ < 1 := fun e he => by
      have hmem : (z : Ω) ^ e * A.coeff e (toFieldElem C f) / C.x i ∈ C.R := hα.2 i (toFieldElem C f) hf e
      have heq : q e = (z : Ω) ^ e * A.coeff e (toFieldElem C f) / C.x i := by simp only [q, coe_scaledCoeff, hf]
      rw [heq]
      exact lt_of_le_of_ne (norm_le_one_of_mem_centerRing C hmem) (fun h => hβ ⟨toFieldElem C f, e, he, Or.inr ⟨i, hf, h⟩⟩)
    obtain ⟨B, -, hB1, hB⟩ := exists_norm_le_lt_one_of_tendsToZero _ hqnull hqlt
    have hs := summable_mul_pow_of_tendsToZero _ (hnull f) c hc.le
    unfold translateIdentityEval
    rw [hs.tsum_eq_zero_add, scaledCoeff_zero_eq_self, pow_zero, mul_one, add_sub_cancel_left]
    have hsplit : (∑' e, (scaledCoeff A C z hα (e + 1) f : Ω) * c ^ (e + 1)) =
        f * ∑' e, q (e + 1) * c ^ (e + 1) := by
      rw [← tsum_mul_left]; congr 1; ext e; rw [hq]; ring
    rw [hsplit, norm_mul]
    have hle : ‖∑' e, q (e + 1) * c ^ (e + 1)‖ ≤ B :=
      IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (le_trans (norm_nonneg _) (hB 1 one_pos))
        (fun e => by rw [norm_mul, norm_pow, hc, one_pow, mul_one]; exact hB _ (Nat.succ_pos e))
    calc ‖(f : Ω)‖ * ‖∑' e, q (e + 1) * c ^ (e + 1)‖ ≤ ‖(f : Ω)‖ * B := by gcongr
      _ < ‖(f : Ω)‖ * 1 := by gcongr
      _ = ‖(f : Ω)‖ := mul_one _

theorem isFlowTranslate_translateIdentityAlgHom (hnull : ∀ f : C.R, TendsToZero (fun e => (scaledCoeff A C z hα e f : Ω))) (hc : ‖c‖ ≤ 1)
    (Z : Set Ω)
    (hZ : ∀ y ∈ Z, ∃ f : L, (f : Ω) = y ∧ A.τ f = PowerSeries.C f ∧ y ∈ C.R)
    (hSg : (A.Sg : Set Ω) ⊆ C.R) :
    IsFlowTranslate k Ω A z c Z C.R.val (translateIdentityAlgHom A C z hα hnull hc) := by
  refine ⟨fun f hfZ => ?_, fun f f' hf hff' => ?_⟩
  · obtain ⟨g, hg, hτ, -⟩ := hZ f hfZ
    have hgf : toFieldElem C f = g := Subtype.ext hg.symm
    rw [translateIdentityAlgHom_apply]
    refine translateIdentityEval_eq_self_of_scaledCoeff_eq_zero A C z hα f (fun e he => ?_)
    apply Subtype.ext
    rw [coe_scaledCoeff, hgf, coeff_of_eq_C A e g hτ, if_neg he, mul_zero]
    rfl
  · let co : ℕ → C.R := fun e => ⟨A.coeff e f, hSg (A.Sg_co f e hf)⟩
    refine ⟨co, fun e => rfl, ?_⟩
    have hfL : toFieldElem C f' = f := Subtype.ext hff'.symm
    have heq : (fun e => C.R.val (co e) * (C.R.val z * c) ^ e) =
        fun e => (scaledCoeff A C z hα e f' : Ω) * c ^ e := by
      ext e; rw [coe_scaledCoeff, hfL]; simp only [Subalgebra.coe_val, co]; ring
    rw [heq, translateIdentityAlgHom_apply]
    exact (summable_mul_pow_of_tendsToZero _ (hnull f') c hc).hasSum

end RingAlphaBetaBallCriterion

end Desingularization.LogResolution.FormalFlows
