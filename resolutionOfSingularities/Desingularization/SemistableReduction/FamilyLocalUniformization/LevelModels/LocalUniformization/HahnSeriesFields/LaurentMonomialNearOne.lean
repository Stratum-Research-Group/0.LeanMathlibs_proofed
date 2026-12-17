import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.SecondExtensionClosure
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HahnSeriesFields.ResidueTranscendenceDegreeNearPoints
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ResidueTrdegBound
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

theorem norm_eq_one_of_norm_sub_one_lt_one {y : Ω} (hy : ‖y - 1‖ < 1) : ‖y‖ = 1 := by
  have e : y = (y - 1) + 1 := by ring
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact hy.ne), norm_one]
  exact max_eq_right hy.le

theorem norm_mul_sub_one_lt_one {y z : Ω} (hy : ‖y - 1‖ < 1) (hz : ‖z - 1‖ < 1) : ‖y * z - 1‖ < 1 := by
  have e : y * z - 1 = (y - 1) * z + (z - 1) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ hz)
  rw [norm_mul, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ResidueTrdegBound.norm_eq_one_of_norm_sub_one_lt_one hz, mul_one]
  exact hy

theorem norm_inv_sub_one_lt_one {y : Ω} (hy : ‖y - 1‖ < 1) : ‖y⁻¹ - 1‖ < 1 := by
  have h1 := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ResidueTrdegBound.norm_eq_one_of_norm_sub_one_lt_one hy
  have h0 : y ≠ 0 := by
    rintro rfl
    simp at h1
  have e : y⁻¹ - 1 = (1 - y) / y := by field_simp
  rw [e, norm_div, h1, div_one, norm_sub_rev]
  exact hy

theorem norm_pow_sub_one_lt_one {y : Ω} (hy : ‖y - 1‖ < 1) (n : ℕ) : ‖y ^ n - 1‖ < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ResidueTrdegBound.norm_mul_sub_one_lt_one ih hy

theorem norm_zpow_sub_one_lt_one {y : Ω} (hy : ‖y - 1‖ < 1) (n : ℤ) : ‖y ^ n - 1‖ < 1 := by
  rcases n with n | n
  · rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ResidueTrdegBound.norm_pow_sub_one_lt_one hy n
  · rw [zpow_negSucc]
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ResidueTrdegBound.norm_inv_sub_one_lt_one (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ResidueTrdegBound.norm_pow_sub_one_lt_one hy _)

theorem norm_laurentMonomial_sub_one_lt_one {ι : Type} [Fintype ι] {y : ι → Ω} (hy : ∀ i, ‖y i - 1‖ < 1) (e : ι → ℤ) :
    ‖Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial y e - 1‖ < 1 := by
  unfold Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial
  refine Finset.prod_induction _ (fun z => ‖z - 1‖ < 1) (fun _ _ ha hb => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ResidueTrdegBound.norm_mul_sub_one_lt_one ha hb) (by simp)
    fun i _ => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ResidueTrdegBound.norm_zpow_sub_one_lt_one (hy i) (e i)

theorem laurentMonomial_mul {ι : Type} [Fintype ι] (u v : ι → Ω) (e : ι → ℤ) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (fun i => u i * v i) e = Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial u e * Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial v e := by
  simp only [Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial, mul_zpow, Finset.prod_mul_distrib]

theorem map_laurentMonomial {L : Type*} [Field L] (φ : L →+* Ω) {ι : Type} [Fintype ι] (u : ι → L) (e : ι → ℤ) :
    φ (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial u e) = Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial (fun i => φ (u i)) e := by
  simp only [Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.laurentMonomial, map_prod, map_zpow₀]

theorem norm_mul_sub_self_lt_one {z y : Ω} (hz : ‖z‖ = 1) (hy : ‖y - 1‖ < 1) : ‖z * y - z‖ < 1 := by
  have e : z * y - z = z * (y - 1) := by ring
  rw [e, norm_mul, hz, one_mul]
  exact hy
end

end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ResidueTrdegBound
