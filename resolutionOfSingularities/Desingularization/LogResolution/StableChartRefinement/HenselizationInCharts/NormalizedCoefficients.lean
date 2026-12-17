import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.Convolution
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
namespace RingAlphaBetaBallCriterion
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} (A : PowerSeriesFlow L) (z : Ω)

noncomputable def normalizedCoeff (g : L) (e : ℕ) : Ω := z ^ e * A.coeff e g / (g : Ω)

theorem normalizedCoeff_apply_zero (g : L) (hg : (g : Ω) ≠ 0) : normalizedCoeff A z g 0 = 1 := by
  simp [normalizedCoeff, coeff_zero_eq_self, hg]

theorem normalizedCoeff_mul (g h : L) (hg : (g : Ω) ≠ 0) (hh : (h : Ω) ≠ 0) (e : ℕ) :
    normalizedCoeff A z (g * h) e = convolution (normalizedCoeff A z g) (normalizedCoeff A z h) e := by
  unfold normalizedCoeff convolution
  rw [coeff_mul, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [← hp, pow_add, IntermediateField.coe_mul]
  field_simp

theorem normalizedCoeff_one (e : ℕ) : normalizedCoeff A z 1 e = if e = 0 then 1 else 0 := by
  have h := coeff_algebraMap A e (1 : k)
  rw [map_one, map_one] at h
  unfold normalizedCoeff
  rw [h]
  split_ifs with he
  · subst he; simp
  · simp

theorem convolution_normalizedCoeff_inv (g : L) (hg : (g : Ω) ≠ 0) (e : ℕ) :
    convolution (normalizedCoeff A z g) (normalizedCoeff A z g⁻¹) e = if e = 0 then 1 else 0 := by
  have hg' : (g : L) ≠ 0 := fun h => hg (by rw [h]; rfl)
  have hi : ((g⁻¹ : L) : Ω) ≠ 0 := by rw [IntermediateField.coe_inv]; exact inv_ne_zero hg
  rw [← normalizedCoeff_mul A z g g⁻¹ hg hi, mul_inv_cancel₀ hg', normalizedCoeff_one]

section
variable (C : ValuationChart (normValuation Ω) L)

def HasNormalizedCoeffsInChart (g : L) : Prop := (g : Ω) ≠ 0 ∧ ∀ e, normalizedCoeff A z g e ∈ C.R

theorem HasNormalizedCoeffsInChart.mul {g h : L} (hg : HasNormalizedCoeffsInChart A z C g) (hh : HasNormalizedCoeffsInChart A z C h) : HasNormalizedCoeffsInChart A z C (g * h) := by
  refine ⟨by rw [IntermediateField.coe_mul]; exact mul_ne_zero hg.1 hh.1, fun e => ?_⟩
  rw [normalizedCoeff_mul A z g h hg.1 hh.1]
  exact convolution_mem C.R hg.2 hh.2 e

theorem HasNormalizedCoeffsInChart.inv {g : L} (hg : HasNormalizedCoeffsInChart A z C g) : HasNormalizedCoeffsInChart A z C g⁻¹ := by
  refine ⟨by rw [IntermediateField.coe_inv]; exact inv_ne_zero hg.1, ?_⟩
  exact mem_of_convolution_eq_single C.R (normalizedCoeff_apply_zero A z g hg.1) hg.2 (convolution_normalizedCoeff_inv A z g hg.1)

theorem HasNormalizedCoeffsInChart.one : HasNormalizedCoeffsInChart A z C 1 := by
  refine ⟨by simp, fun e => ?_⟩
  rw [normalizedCoeff_one]; split_ifs <;> simp

theorem HasNormalizedCoeffsInChart.pow {g : L} (hg : HasNormalizedCoeffsInChart A z C g) (n : ℕ) : HasNormalizedCoeffsInChart A z C (g ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact HasNormalizedCoeffsInChart.one A z C
  | succ n ih => rw [pow_succ]; exact ih.mul A z C hg

theorem HasNormalizedCoeffsInChart.zpow {g : L} (hg : HasNormalizedCoeffsInChart A z C g) (n : ℤ) : HasNormalizedCoeffsInChart A z C (g ^ n) := by
  rcases n with n | n
  · rw [Int.ofNat_eq_coe, zpow_natCast]; exact hg.pow A z C n
  · rw [zpow_negSucc]; exact (hg.pow A z C _).inv A z C

theorem HasNormalizedCoeffsInChart.prod {ι : Type} (s : Finset ι) {F : ι → L} (h : ∀ i ∈ s, HasNormalizedCoeffsInChart A z C (F i)) :
    HasNormalizedCoeffsInChart A z C (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact HasNormalizedCoeffsInChart.one A z C
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul A z C
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

end

end RingAlphaBetaBallCriterion
end Desingularization.LogResolution.FormalFlows
