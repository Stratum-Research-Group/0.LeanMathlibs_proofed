import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.FieldOfDefinitionAdjoin
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CoeffsInSubfield
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K] {σ : Type}

theorem exists_subfield_ge_and_contains_finset {K₀ : Subfield K} (h : IsFieldOfDefinition vk K₀) (H : Finset K) :
    ∃ K₁ : Subfield K, IsFieldOfDefinition vk K₁ ∧ K₀ ≤ K₁ ∧ ∀ x ∈ H, x ∈ K₁ := by
  obtain ⟨C, hC, hH⟩ := Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.exists_isFieldOfDefinition_adjoin_constants_and_mem h H
  exact ⟨_, hC, fun x hx => Subfield.subset_closure (Or.inl hx), hH⟩

theorem exists_common_upper_subfield {K₁ K₂ : Subfield K} (h₁ : IsFieldOfDefinition vk K₁) (h₂ : IsFieldOfDefinition vk K₂) :
    ∃ K₃ : Subfield K, IsFieldOfDefinition vk K₃ ∧ K₁ ≤ K₃ ∧ K₂ ≤ K₃ := by
  obtain ⟨S, hS⟩ := h₁.fg
  obtain ⟨S₂, hS₂⟩ := h₂.fg
  obtain ⟨K₃, h₃, h23, hS3⟩ := exists_subfield_ge_and_contains_finset h₂ S
  refine ⟨K₃, h₃, ?_, h23⟩
  rw [hS, Subfield.closure_le]
  rintro x (hx | hx)
  · exact h23 (by rw [hS₂]; exact Subfield.subset_closure (Or.inl hx))
  · exact hS3 x hx

theorem coeffsInSubfield_C (hex : ∃ K₀ : Subfield K, IsFieldOfDefinition vk K₀) (c : K) : HasCoeffsInFieldOfDefinition vk (C c : MvPowerSeries σ K) := by
  classical
  obtain ⟨K₀, h⟩ := hex
  obtain ⟨K₁, h₁, -, hc⟩ := exists_subfield_ge_and_contains_finset h {c}
  refine ⟨K₁, h₁, fun d => ?_⟩
  rw [coeff_C]; split_ifs
  · exact hc c (Finset.mem_singleton_self c)
  · exact K₁.zero_mem

theorem coeffsInSubfield_X (hex : ∃ K₀ : Subfield K, IsFieldOfDefinition vk K₀) (j : σ) : HasCoeffsInFieldOfDefinition vk (X j : MvPowerSeries σ K) := by
  classical
  obtain ⟨K₀, h⟩ := hex
  refine ⟨K₀, h, fun d => ?_⟩
  rw [coeff_X]; split_ifs
  · exact K₀.one_mem
  · exact K₀.zero_mem

theorem coeffsInSubfield_add {F G : MvPowerSeries σ K} (hF : HasCoeffsInFieldOfDefinition vk F) (hG : HasCoeffsInFieldOfDefinition vk G) : HasCoeffsInFieldOfDefinition vk (F + G) := by
  obtain ⟨K₁, h₁, hF⟩ := hF
  obtain ⟨K₂, h₂, hG⟩ := hG
  obtain ⟨K₃, h₃, h13, h23⟩ := exists_common_upper_subfield h₁ h₂
  exact ⟨K₃, h₃, fun d => by rw [map_add]; exact K₃.add_mem (h13 (hF d)) (h23 (hG d))⟩

theorem coeffsInSubfield_neg {F : MvPowerSeries σ K} (hF : HasCoeffsInFieldOfDefinition vk F) : HasCoeffsInFieldOfDefinition vk (-F) := by
  obtain ⟨K₁, h₁, hF⟩ := hF
  exact ⟨K₁, h₁, fun d => by rw [map_neg]; exact K₁.neg_mem (hF d)⟩

theorem coeffsInSubfield_sub {F G : MvPowerSeries σ K} (hF : HasCoeffsInFieldOfDefinition vk F) (hG : HasCoeffsInFieldOfDefinition vk G) : HasCoeffsInFieldOfDefinition vk (F - G) := by
  rw [sub_eq_add_neg]; exact coeffsInSubfield_add hF (coeffsInSubfield_neg hG)

theorem coeffsInSubfield_mul {F G : MvPowerSeries σ K} (hF : HasCoeffsInFieldOfDefinition vk F) (hG : HasCoeffsInFieldOfDefinition vk G) : HasCoeffsInFieldOfDefinition vk (F * G) := by
  classical
  obtain ⟨K₁, h₁, hF⟩ := hF
  obtain ⟨K₂, h₂, hG⟩ := hG
  obtain ⟨K₃, h₃, h13, h23⟩ := exists_common_upper_subfield h₁ h₂
  exact ⟨K₃, h₃, fun d => by
    rw [coeff_mul]; exact K₃.sum_mem fun q _ => K₃.mul_mem (h13 (hF _)) (h23 (hG _))⟩

theorem coeffsInSubfield_of_mem_adjoin (hex : ∃ K₀ : Subfield K, IsFieldOfDefinition vk K₀) {T : Set (MvPowerSeries σ K)} (hT : ∀ F ∈ T, HasCoeffsInFieldOfDefinition vk F)
    {F : MvPowerSeries σ K} (hF : F ∈ Algebra.adjoin vk.integer T) : HasCoeffsInFieldOfDefinition vk F := by
  induction hF using Algebra.adjoin_induction with
  | mem x hx => exact hT x hx
  | algebraMap r => rw [MvPowerSeries.algebraMap_apply]; exact coeffsInSubfield_C hex _
  | add x y _ _ hx hy => exact coeffsInSubfield_add hx hy
  | mul x y _ _ hx hy => exact coeffsInSubfield_mul hx hy

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CoeffsInSubfield
