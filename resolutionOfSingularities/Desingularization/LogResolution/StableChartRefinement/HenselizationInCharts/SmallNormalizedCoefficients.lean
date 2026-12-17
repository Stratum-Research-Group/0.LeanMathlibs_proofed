import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.NullSequences
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
namespace RingAlphaBetaBallCriterion
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} (A : PowerSeriesFlow L) (z : Ω) (C : ValuationChart (normValuation Ω) L)

def HasSmallNormalizedCoeffs (g : L) : Prop := HasNormalizedCoeffsInChart A z C g ∧ ∀ e, 0 < e → ‖normalizedCoeff A z g e‖ < 1

theorem HasSmallNormalizedCoeffs.mul {g h : L} (hg : HasSmallNormalizedCoeffs A z C g) (hh : HasSmallNormalizedCoeffs A z C h) : HasSmallNormalizedCoeffs A z C (g * h) := by
  refine ⟨hg.1.mul A z C hh.1, fun e he => ?_⟩
  rw [normalizedCoeff_mul A z g h hg.1.1 hh.1.1]
  exact norm_convolution_lt_one (fun e => norm_le_one_of_mem_centerRing C (hg.1.2 e)) (fun e => norm_le_one_of_mem_centerRing C (hh.1.2 e)) hg.2 hh.2 e he

theorem HasSmallNormalizedCoeffs.inv {g : L} (hg : HasSmallNormalizedCoeffs A z C g) : HasSmallNormalizedCoeffs A z C g⁻¹ := by
  refine ⟨hg.1.inv A z C, fun e he => ?_⟩
  exact (norm_lt_one_of_convolution_eq_single (normalizedCoeff_apply_zero A z g hg.1.1) (fun e => norm_le_one_of_mem_centerRing C (hg.1.2 e)) hg.2
    (convolution_normalizedCoeff_inv A z g hg.1.1) e).2 he

theorem HasSmallNormalizedCoeffs.one : HasSmallNormalizedCoeffs A z C 1 := by
  refine ⟨Desingularization.LogResolution.FormalFlows.RingAlphaBetaBallCriterion.HasNormalizedCoeffsInChart.one A z C, fun e he => ?_⟩
  rw [normalizedCoeff_one, if_neg (by omega), norm_zero]
  exact zero_lt_one

theorem HasSmallNormalizedCoeffs.pow {g : L} (hg : HasSmallNormalizedCoeffs A z C g) (n : ℕ) : HasSmallNormalizedCoeffs A z C (g ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact HasSmallNormalizedCoeffs.one A z C
  | succ n ih => rw [pow_succ]; exact ih.mul A z C hg

theorem HasSmallNormalizedCoeffs.zpow {g : L} (hg : HasSmallNormalizedCoeffs A z C g) (n : ℤ) : HasSmallNormalizedCoeffs A z C (g ^ n) := by
  rcases n with n | n
  · rw [Int.ofNat_eq_coe, zpow_natCast]
    exact hg.pow A z C n
  · rw [zpow_negSucc]
    exact (hg.pow A z C _).inv A z C

theorem HasSmallNormalizedCoeffs.prod {ι : Type} (s : Finset ι) {F : ι → L} (h : ∀ i ∈ s, HasSmallNormalizedCoeffs A z C (F i)) :
    HasSmallNormalizedCoeffs A z C (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact HasSmallNormalizedCoeffs.one A z C
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul A z C
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem hasSmallNormalizedCoeffs_of_isMonomial (hα : ScaledCoeffsMemCenterRing A C z) (hβ : ¬ ExistsScaledCoeffNormOne A C z) (g : L) (hg : C.IsMonomial (g : Ω)) :
    HasSmallNormalizedCoeffs A z C g := by
  obtain ⟨e, he, hw, a, hga⟩ := hg
  let eL : L := ⟨e, mem_of_mem_centerRing C he⟩
  let xL : Fin C.r → L := fun i => ⟨C.x i, mem_of_mem_centerRing C (C.x_mem i).1⟩
  have hgL : g = eL * ∏ i, xL i ^ a i := by
    apply Subtype.ext
    rw [hga]
    show _ = L.val (eL * ∏ i, xL i ^ a i)
    rw [map_mul, map_prod]
    simp only [map_zpow₀]
    rfl
  have he1 : ‖e‖ = 1 := by
    have : ‖e‖₊ = 1 := hw
    rw [← coe_nnnorm, this, NNReal.coe_one]
  have he0 : e ≠ 0 := by
    intro h
    rw [h, norm_zero] at he1
    exact zero_ne_one he1
  have hE : HasSmallNormalizedCoeffs A z C eL := by
    refine ⟨⟨he0, fun n => ?_⟩, fun n hn => ?_⟩
    · have h1 : z ^ n * A.coeff n eL ∈ C.R := hα.1 eL he n
      have h2 : e⁻¹ ∈ C.R := by
        refine (ValuationChart.isMonomial_of_valuation_eq_one C he hw).inv.mem_centerRing_of_valuation_eq_one ?_
        rw [map_inv₀, hw, inv_one]
      show z ^ n * A.coeff n eL / e ∈ C.R
      rw [div_eq_mul_inv]
      exact Subalgebra.mul_mem _ h1 h2
    · show ‖z ^ n * A.coeff n eL / e‖ < 1
      rw [norm_div, he1, div_one]
      exact lt_of_le_of_ne (norm_le_one_of_mem_centerRing C (hα.1 eL he n))
        (fun h => hβ ⟨eL, n, hn, Or.inl ⟨he, h⟩⟩)
  have hX : ∀ i, HasSmallNormalizedCoeffs A z C (xL i) := fun i =>
    ⟨⟨C.valIndep.1 i, fun n => hα.2 i (xL i) rfl n⟩, fun n hn =>
      lt_of_le_of_ne (norm_le_one_of_mem_centerRing C (hα.2 i (xL i) rfl n))
        (fun h => hβ ⟨xL i, n, hn, Or.inr ⟨i, rfl, h⟩⟩)⟩
  rw [hgL]
  exact hE.mul A z C (HasSmallNormalizedCoeffs.prod A z C _ (fun i _ => (hX i).zpow A z C (a i)))

end RingAlphaBetaBallCriterion
end Desingularization.LogResolution.FormalFlows
