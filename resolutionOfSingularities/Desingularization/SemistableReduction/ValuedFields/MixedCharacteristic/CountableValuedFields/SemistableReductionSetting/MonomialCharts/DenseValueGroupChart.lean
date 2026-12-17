import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.LocalUniformizationReduction.AdmissibleMonomial
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.LocalUniformizationReduction.CommonDenominator
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CountableValuedFields.SemistableReductionSetting.MonomialCharts.Monomialization
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CountableValuedFields.SemistableReductionSetting.SemistableReductionSetting
open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.HenselianCase.LocalReduction.ChartRefinement
open Desingularization.SemistableReduction.RegularModels Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.LocalUniformizationReduction
open Desingularization.SemistableReduction.RegularModels
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.HenselianCase
open Desingularization.SemistableReduction.RegularModels.LocalUniformization
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm hiding linkOfVertex

theorem valueGroup_dense_chart (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : DenominatorClearing p w C := by
  classical
  intro _ _ r s x W θ hsh _ A hA
  obtain ⟨t, ht⟩ := hA.1
  choose n hn d hd hd0 hnd using fun j => exists_representative hA (numerator_mem (C := C) x W θ j)
  have hz : ∀ j, coordinateFunction x W θ j * d j = n j := fun j => by rw [hnd j, div_mul_cancel₀ _ (hd0 j)]
  have htA : ∀ a ∈ t, a ∈ A := fun a ha => ht ▸ Algebra.subset_adjoin ha
  refine ⟨(t ∪ Finset.univ.image d).filter (· ≠ 0), fun φ hφ => ?_, fun π x' hadm hsee => ?_⟩
  · obtain ⟨hφ1, hφ0⟩ := Finset.mem_filter.1 hφ
    have hφA : φ ∈ A := by
      rcases Finset.mem_union.1 hφ1 with h | h
      · exact htA φ h
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
        exact hd j
    exact ⟨(hA.2.2 φ).2 ⟨φ, hφA, 1, A.one_mem, (div_one φ).symm⟩, hφ0⟩
  have hx' := ne_zero_of_isAdmissible hsh.1.1 hadm
  have hR : ∀ a ∈ A, a ∈ LocalizedCoordinateRing w C π x' W θ := by
    intro a ha
    have hsub : (t : Set Ω) ⊆ valuationCenterSubset (BlowupChartRing w C π x' W θ) := by
      intro b hb
      by_cases hb0 : b = 0
      · rw [hb0]; exact (valuationCenterSubset (BlowupChartRing w C π x' W θ)).zero_mem
      · exact (hsee b (Finset.mem_filter.2 ⟨Finset.mem_union_left _ hb, hb0⟩)).2.1 (hA.2.1 b (htA b hb))
    rw [← ht] at ha
    exact Algebra.adjoin_le hsub ha
  refine ⟨hR, fun f hf => ?_⟩
  have hf' : ∃ g ∈ BlowupChartRing w C π x' W θ, ∃ h ∈ BlowupChartRing w C π x' W θ, w h = 1 ∧ f = g / h := hf
  obtain ⟨g, hg, h, hh, wh, rfl⟩ := hf'
  obtain ⟨δ₁, h₁, N₁, m₁⟩ := mul_mem_chartRing hadm n d hn hd hz hg
  obtain ⟨δ₂, h₂, N₂, m₂⟩ := mul_mem_chartRing hadm n d hn hd hz hh
  have hD : (∏ j, d j) ∈ A := prod_mem fun j _ => hd j
  have hDm : Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.LocalUniformizationReduction.Monomialization w C (LocalizedCoordinateRing w C π x' W θ) x' (∏ j, d j) :=
    Finset.prod_induction d (Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.LocalUniformizationReduction.Monomialization w C (LocalizedCoordinateRing w C π x' W θ) x') (fun _ _ ha hb => ha.mul hx' hb) Monomialization.one
      fun j _ => (hsee (d j) (Finset.mem_filter.2 ⟨Finset.mem_union_right _
        (Finset.mem_image.2 ⟨j, Finset.mem_univ j, rfl⟩), hd0 j⟩)).1
  have hh0 : h ≠ 0 := ne_zero_of_valuation_eq_one wh
  refine ⟨algebraMap C Ω ((δ₁ : C) * δ₂) * (h * (∏ j, d j) ^ (N₁ + N₂)), ?_, ?_, ?_⟩
  · have e : algebraMap C Ω ((δ₁ : C) * δ₂) * (h * (∏ j, d j) ^ (N₁ + N₂)) =
        (algebraMap (valuationRing C w) Ω δ₁ * (∏ j, d j) ^ N₁) * (algebraMap (valuationRing C w) Ω δ₂ * (∏ j, d j) ^ N₂ * h) := by
      rw [algebraMap_mem_integers, algebraMap_mem_integers, map_mul, pow_add]; ring
    rw [e]
    exact A.mul_mem (A.mul_mem (A.algebraMap_mem _) (A.pow_mem hD _)) m₂
  · exact Monomialization.const_mul _ (mul_ne_zero h₁ h₂)
      (Monomialization.unit_mul (mem_center_of_mem hh) wh (hDm.pow hx' _))
  · have e : g / h * (algebraMap C Ω ((δ₁ : C) * δ₂) * (h * (∏ j, d j) ^ (N₁ + N₂))) =
        (algebraMap (valuationRing C w) Ω δ₂ * (∏ j, d j) ^ N₂) * (algebraMap (valuationRing C w) Ω δ₁ * (∏ j, d j) ^ N₁ * g) := by
      rw [div_mul_eq_mul_div, div_eq_iff hh0, algebraMap_mem_integers, algebraMap_mem_integers, map_mul, pow_add]; ring
    rw [e]
    exact A.mul_mem (A.mul_mem (A.algebraMap_mem _) (A.pow_mem hD _)) m₁

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.HenselianCase.LocalReduction.ChartRefinement
