import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CoefficientsTendingToZero
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace FlowRingFormIffBallForm
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} (A : FormalFlow L) (z : Ω) (C : ValuationChart (normValuation Ω) L)

def NormalizedCoeffsNormLtOne (g : L) : Prop := NormalizedCoeffsMemRing A z C g ∧ ∀ e, 0 < e → ‖normalizedCoeff A z g e‖ < 1

theorem NormalizedCoeffsNormLtOne.mul {g h : L} (hg : NormalizedCoeffsNormLtOne A z C g) (hh : NormalizedCoeffsNormLtOne A z C h) : NormalizedCoeffsNormLtOne A z C (g * h) := by
  refine ⟨hg.1.mul A z C hh.1, fun e he => ?_⟩
  rw [normalizedCoeff_mul A z g h hg.1.1 hh.1.1]
  exact norm_convolution_lt_one (fun e => norm_le_one_of_mem_ring C (hg.1.2 e)) (fun e => norm_le_one_of_mem_ring C (hh.1.2 e)) hg.2 hh.2 e he

theorem NormalizedCoeffsNormLtOne.inv {g : L} (hg : NormalizedCoeffsNormLtOne A z C g) : NormalizedCoeffsNormLtOne A z C g⁻¹ := by
  refine ⟨hg.1.inv A z C, fun e he => ?_⟩
  exact (norm_inverse_le_one_and_lt_one (normalizedCoeff_apply_zero A z g hg.1.1) (fun e => norm_le_one_of_mem_ring C (hg.1.2 e)) hg.2
    (convolution_normalizedCoeff_inv A z g hg.1.1) e).2 he

theorem NormalizedCoeffsNormLtOne.one : NormalizedCoeffsNormLtOne A z C 1 := by
  refine ⟨Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FlowRingFormIffBallForm.NormalizedCoeffsMemRing.one A z C, fun e he => ?_⟩
  rw [normalizedCoeff_one, if_neg (by omega), norm_zero]
  exact zero_lt_one

theorem NormalizedCoeffsNormLtOne.pow {g : L} (hg : NormalizedCoeffsNormLtOne A z C g) (n : ℕ) : NormalizedCoeffsNormLtOne A z C (g ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact NormalizedCoeffsNormLtOne.one A z C
  | succ n ih => rw [pow_succ]; exact ih.mul A z C hg

theorem NormalizedCoeffsNormLtOne.zpow {g : L} (hg : NormalizedCoeffsNormLtOne A z C g) (n : ℤ) : NormalizedCoeffsNormLtOne A z C (g ^ n) := by
  rcases n with n | n
  · rw [Int.ofNat_eq_coe, zpow_natCast]; exact hg.pow A z C n
  · rw [zpow_negSucc]; exact (hg.pow A z C _).inv A z C

theorem NormalizedCoeffsNormLtOne.prod {ι : Type} (s : Finset ι) {F : ι → L} (h : ∀ i ∈ s, NormalizedCoeffsNormLtOne A z C (F i)) :
    NormalizedCoeffsNormLtOne A z C (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact NormalizedCoeffsNormLtOne.one A z C
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul A z C
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem normalizedCoeffsNormLtOne_of_isMonomial (hα : FlowCoeffsIntegral A C z) (hβ : ¬ HasUnitFlowCoeff A C z) (g : L) (hg : C.IsMonomial (g : Ω)) :
    NormalizedCoeffsNormLtOne A z C g := by
  obtain ⟨γ, hγ, e, he, hw, a, hga⟩ := hg
  let γL : L := algebraMap k L γ
  let eL : L := ⟨e, mem_of_mem_ring C he⟩
  let xL : Fin C.r → L := fun i => ⟨C.x i, mem_of_mem_ring C (C.x_mem i).1⟩
  have hgL : g = γL * eL * ∏ i, xL i ^ a i := by
    apply Subtype.ext
    rw [hga]
    show _ = L.val (γL * eL * ∏ i, xL i ^ a i)
    rw [map_mul, map_mul, map_prod]
    simp only [map_zpow₀]
    rfl
  have he1 : ‖e‖ = 1 := by
    have : ‖e‖₊ = 1 := hw
    rw [← coe_nnnorm, this, NNReal.coe_one]
  have he0 : e ≠ 0 := by
    intro h
    rw [h, norm_zero] at he1
    exact zero_ne_one he1
  have hE : NormalizedCoeffsNormLtOne A z C eL := by
    refine ⟨⟨he0, fun n => ?_⟩, fun n hn => ?_⟩
    · have h1 : z ^ n * A.coeff n eL ∈ C.R := hα.1 eL he n
      have h2 : e⁻¹ ∈ C.R := by
        refine (ValuationChart.isMonomial_of_valuation_eq_one C he hw).inv.mem_ring_of_valuation_eq_one ?_
        rw [map_inv₀, hw, inv_one]
      show z ^ n * A.coeff n eL / e ∈ C.R
      rw [div_eq_mul_inv]
      exact Subalgebra.mul_mem _ h1 h2
    · show ‖z ^ n * A.coeff n eL / e‖ < 1
      rw [norm_div, he1, div_one]
      exact lt_of_le_of_ne (norm_le_one_of_mem_ring C (hα.1 eL he n))
        (fun h => hβ ⟨eL, n, hn, Or.inl ⟨he, h⟩⟩)
  have hX : ∀ i, NormalizedCoeffsNormLtOne A z C (xL i) := fun i =>
    ⟨⟨C.valIndep.1 i, fun n => hα.2 i (xL i) rfl n⟩, fun n hn =>
      lt_of_le_of_ne (norm_le_one_of_mem_ring C (hα.2 i (xL i) rfl n))
        (fun h => hβ ⟨xL i, n, hn, Or.inr ⟨i, rfl, h⟩⟩)⟩
  have hΓ : NormalizedCoeffsNormLtOne A z C γL := by
    refine ⟨⟨(map_ne_zero _).2 hγ, fun n => ?_⟩, fun n hn => ?_⟩
    · show z ^ n * A.coeff n (algebraMap k L γ) / ((algebraMap k L γ : L) : Ω) ∈ C.R
      rw [coeff_algebraMap A n γ]
      split_ifs with hn
      · subst hn
        rw [pow_zero, one_mul, show ((algebraMap k L γ : L) : Ω) = algebraMap k Ω γ from rfl,
          div_self ((map_ne_zero _).2 hγ)]
        exact one_mem _
      · rw [mul_zero, zero_div]
        exact zero_mem _
    · show ‖z ^ n * A.coeff n (algebraMap k L γ) / ((algebraMap k L γ : L) : Ω)‖ < 1
      rw [coeff_algebraMap A n γ, if_neg (by omega), mul_zero, zero_div, norm_zero]
      exact zero_lt_one
  rw [hgL]
  exact (hΓ.mul A z C hE).mul A z C (NormalizedCoeffsNormLtOne.prod A z C _ (fun i _ => (hX i).zpow A z C (a i)))

end FlowRingFormIffBallForm
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
