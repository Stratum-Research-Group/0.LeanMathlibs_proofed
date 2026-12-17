import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.NormalizedCoeffsNormLtOne
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace FlowRingFormIffBallForm
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} (A : FormalFlow L) (z : Ω) (C : ValuationChart (normValuation Ω) L)

theorem tendsToZero_scaledCoeff (hα : FlowCoeffsIntegral A C z) (hβ : ¬ HasUnitFlowCoeff A C z) (hSg : (A.Sg : Set Ω) ⊆ C.R)
    (A₀ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hA₀ : (A₀ : Set Ω) ⊆ A.Sg) (hDen : C.HasMonomialDenominatorsOver A₀) (hz1 : ‖z‖ < 1)
    (f : L) (hf : (f : Ω) ∈ C.R) : TendsToZero (fun e => z ^ e * A.coeff e f) := by
  obtain ⟨b0, hbA, hbM, hfb⟩ := hDen.2 f hf
  let bL : L := ⟨b0, mem_of_mem_ring C (hDen.1 hbA)⟩
  have hbM' : C.IsMonomial (bL : Ω) := hbM
  have hb0 : (bL : Ω) ≠ 0 := hbM.ne_zero
  have hbSg : (bL : Ω) ∈ A.Sg := hA₀ hbA
  have hnSg : ((f * bL : L) : Ω) ∈ A.Sg := by
    rw [IntermediateField.coe_mul]; exact hA₀ hfb
  have hbpos : 0 < ‖(bL : Ω)‖ := norm_pos_iff.2 hb0
  let ν : ℕ → Ω := fun e => z ^ e * A.coeff e (f * bL) / bL
  have hν : ∀ e, ‖ν e‖ ≤ ‖(bL : Ω)‖⁻¹ * ‖z‖ ^ e := by
    intro e
    simp only [ν, norm_div, norm_mul, norm_pow]
    have : ‖A.coeff e (f * bL)‖ ≤ 1 := norm_le_one_of_mem_ring C (hSg (A.Sg_co _ e hnSg))
    rw [div_eq_inv_mul]
    gcongr
    calc ‖z‖ ^ e * ‖A.coeff e (f * bL)‖ ≤ ‖z‖ ^ e * 1 := by gcongr
      _ = ‖z‖ ^ e := mul_one _
  have hδ : ∀ e, ‖normalizedCoeff A z bL e‖ ≤ ‖(bL : Ω)‖⁻¹ * ‖z‖ ^ e := by
    intro e
    simp only [normalizedCoeff, norm_div, norm_mul, norm_pow]
    have : ‖A.coeff e bL‖ ≤ 1 := norm_le_one_of_mem_ring C (hSg (A.Sg_co _ e hbSg))
    rw [div_eq_inv_mul]
    gcongr
    calc ‖z‖ ^ e * ‖A.coeff e bL‖ ≤ ‖z‖ ^ e * 1 := by gcongr
      _ = ‖z‖ ^ e := mul_one _
  have hgood := normalizedCoeffsNormLtOne_of_isMonomial A z C hα hβ bL hbM'
  have hδnull := tendsToZero_of_norm_le_geometric _ _ _ (norm_nonneg z) hz1 hδ
  obtain ⟨θ, hθ0, hθ1, hθ⟩ := exists_bound_lt_one_of_tendsToZero _ hδnull hgood.2
  obtain ⟨ht1, htnull⟩ := inverse_tendsToZero_of_convolution_eq (normalizedCoeff_apply_zero A z bL hb0) θ hθ0 hθ1 hθ hδnull (convolution_normalizedCoeff_inv A z bL hb0)
  have hid : (fun e => z ^ e * A.coeff e f) = convolution ν (normalizedCoeff A z bL⁻¹) := by
    ext e
    have hf' : f = (f * bL) * bL⁻¹ := by
      have : (bL : L) ≠ 0 := fun h => hb0 (by rw [h]; rfl)
      field_simp
    conv_lhs => rw [hf', coeff_mul, Finset.mul_sum]
    unfold convolution
    refine Finset.sum_congr rfl (fun p hp => ?_)
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    simp only [ν, normalizedCoeff, IntermediateField.coe_inv]
    rw [← hp, pow_add]
    field_simp
  rw [hid]
  exact tendsToZero_convolution _ 1 (inv_nonneg.2 hbpos.le) zero_le_one
    (fun e => (hν e).trans (by
      calc ‖(bL : Ω)‖⁻¹ * ‖z‖ ^ e ≤ ‖(bL : Ω)‖⁻¹ * 1 := by
            gcongr; exact pow_le_one₀ (norm_nonneg _) hz1.le
        _ = ‖(bL : Ω)‖⁻¹ := mul_one _)) ht1 (tendsToZero_of_norm_le_geometric _ _ _ (norm_nonneg z) hz1 hν) htnull

end FlowRingFormIffBallForm
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
