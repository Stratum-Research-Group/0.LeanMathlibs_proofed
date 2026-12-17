import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.FiniteLevelDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.FieldOfDefinitionAdjoin
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]
variable {K : Type u} [Field K] [Algebra k K] {σ : Type}

def seriesWithCoeffsIn (L : Subfield K) (σ : Type) : Subring (MvPowerSeries σ K) where
  carrier := {F | ∀ d, coeff d F ∈ L}
  mul_mem' := by
    intro F G hF hG d
    classical
    rw [coeff_mul]
    exact sum_mem fun p _ => mul_mem (hF _) (hG _)
  one_mem' := by
    intro d
    classical
    rw [coeff_one]; split_ifs
    · exact one_mem _
    · exact zero_mem _
  add_mem' := by
    intro F G hF hG d
    rw [map_add]; exact add_mem (hF d) (hG d)
  zero_mem' := by
    intro d
    rw [map_zero]; exact zero_mem _
  neg_mem' := by
    intro F hF d
    rw [map_neg]; exact neg_mem (hF d)

theorem C_mem_seriesWithCoeffsIn {L : Subfield K} {c : K} (hc : c ∈ L) : (C c : MvPowerSeries σ K) ∈ seriesWithCoeffsIn L σ := by
  intro d
  classical
  rw [coeff_C]
  split_ifs
  · exact hc
  · exact zero_mem _

theorem powerSeriesAlgHom_map_inv (τ : K →ₐ[k] MvPowerSeries σ K) (a : K) : τ a⁻¹ = (τ a)⁻¹ := by
  by_cases h0 : a = 0
  · rw [h0, inv_zero, map_zero, MvPowerSeries.inv_eq_zero.mpr (map_zero _)]
  · have e : τ a⁻¹ * τ a = 1 := by rw [← map_mul, inv_mul_cancel₀ h0, map_one]
    refine (MvPowerSeries.eq_inv_iff_mul_eq_one fun hc => ?_).mpr e
    have e' := congrArg (constantCoeff (σ := σ) (R := K)) e
    rw [map_mul, hc, mul_zero, map_one] at e'
    exact zero_ne_one e'

theorem coeff_mem_of_mem_closure (τ : K →ₐ[k] MvPowerSeries σ K) (L : Subfield K) (T : Set K)
    (hT : ∀ f ∈ T, ∀ d, coeff d (τ f) ∈ L) : ∀ f ∈ Subfield.closure T, ∀ d, coeff d (τ f) ∈ L := by
  classical
  intro f hf
  induction hf using Subfield.closure_induction with
  | mem x hx => exact hT x hx
  | one => rw [map_one]; exact (seriesWithCoeffsIn L σ).one_mem
  | add x y _ _ hx hy => rw [map_add]; exact (seriesWithCoeffsIn L σ).add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact (seriesWithCoeffsIn L σ).neg_mem hx
  | inv x _ hx => rw [powerSeriesAlgHom_map_inv]; exact coeff_inv_mem L hx
  | mul x y _ _ hx hy => rw [map_mul]; exact (seriesWithCoeffsIn L σ).mul_mem hx hy

theorem exists_isFieldOfDefinition_coeff_mem_of_finset (τ : K →ₐ[k] MvPowerSeries σ K) (h : MapsFieldOfDefinitionToPowerSeries vk τ) (H : Finset K) :
    ∃ L : Subfield K, IsFieldOfDefinition vk L ∧ (∀ x ∈ H, x ∈ L) ∧ ∀ f ∈ L, ∀ d, coeff d (τ f) ∈ L := by
  classical
  obtain ⟨L₀, hL₀, hτL⟩ := h
  obtain ⟨Cs, hL, hH⟩ := exists_isFieldOfDefinition_adjoin_constants_and_mem hL₀ H
  refine ⟨_, hL, hH, coeff_mem_of_mem_closure τ _ _ ?_⟩
  rintro z (hz | ⟨c, hc, rfl⟩) d
  · exact Subfield.subset_closure (Or.inl (hτL z hz d))
  · rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply, coeff_C]
    split_ifs
    · exact Subfield.subset_closure (Or.inr ⟨c, hc, rfl⟩)
    · exact zero_mem _

theorem exists_isFieldOfDefinition_coeff_mem_of_constantCoeff (τ : K →ₐ[k] MvPowerSeries σ K) (_hτ : ∀ f, constantCoeff (τ f) = f) (h : MapsFieldOfDefinitionToPowerSeries vk τ) (H : Finset K) :
    ∃ L : Subfield K, IsFieldOfDefinition vk L ∧ (∀ x ∈ H, x ∈ L) ∧ ∀ f ∈ L, ∀ d, coeff d (τ f) ∈ L :=
  exists_isFieldOfDefinition_coeff_mem_of_finset τ h H

theorem moveOfLevelMapsToFiniteLevel_of_discretelyValuedBase (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.MoveOfLevelMapsToFiniteLevel vk := by
  intro K _ _ σ τ h f
  obtain ⟨L, hL, hH, hτL⟩ := exists_isFieldOfDefinition_coeff_mem_of_finset τ h {f}
  exact ⟨L, hL, hτL f (hH f (Finset.mem_singleton_self f))⟩

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
