import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.LocalUniformizationReduction.LocalUniformization
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationCompatibility.EssFiniteType
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.LocalUniformizationReduction.CommonDenominator
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.LocalUniformizationReduction.PolynomialDecomposition
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.LocalUniformizationReduction.ValuationRefinement
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.LocalUniformizationReduction.SeparableResidueChart
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.LocalUniformizationReduction.RationalRankUniformization
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.LocalUniformizationReduction.TranscendenceDegreeChart
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.LocalUniformizationReduction.SeparableResidue
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.LocalUniformizationReduction.OrthogonalTheta
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarInequality.CompletionInequality
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.EtaleChartCenter.ChartOfLifts
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.LocalUniformizationReduction.ReductionToLocalUniformization
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.LocalUniformizationSetting
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationCompatibility.SemistableNormalForm
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CountableValuedFields.SemistableReductionSetting.SemistableReductionSetting
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CountableValuedFields.SemistableReductionSetting.MonomialCharts.DenseValueGroupChart
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CountableValuedFields.SemistableReductionSetting.MonomialCharts.PolynomialDecomposition
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CountableValuedFields.SemistableReductionSetting.MonomialCharts.ChartRefinement
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CountableValuedFields.SemistableReductionSetting.MonomialCharts.SeparableResidueFieldChart
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CountableValuedFields.SemistableReductionSetting.MonomialCharts.TranscendenceDegreeChart
open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.HenselianCase.LocalReduction.ChartRefinement
open Desingularization.SemistableReduction.RegularModels Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.LocalUniformizationReduction
open Desingularization.SemistableReduction.RegularModels
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.HenselianCase
open Desingularization.SemistableReduction.RegularModels.LocalUniformization
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm hiding linkOfVertex

def PolynomialReduction (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : Prop :=
  p.Prime → SemistableReductionSetting p w C → ∀ (r s : ℕ) (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω),
    IsSemistableShape w C x W θ → ∃ θ' : Ω, IsSemistableShape w C x W θ' ∧ OrthogonalTheta w C x W θ' ∧ IsOrthogonalTheta w C x W θ' ∧
      henselization w (grothendieckGroup C x W θ') = henselization w (grothendieckGroup C x W θ)

section
variable {p : ℕ} {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {C : Subfield Ω}

theorem chart_eval_at (hp : p.Prime) (hS : SemistableReductionSetting p w C) {r s : ℕ} {x : Fin r → Ω} {W : Fin s → Ω} {θ : Ω}
    (hsh : IsSemistableShape w C x W θ) (ho : OrthogonalTheta w C x W θ) (hP : IsOrthogonalTheta w C x W θ) (π : C) (x' : Fin r → Ω)
    (hadm : IsAdmissible w C x π x') : ∃ S : MonomialChart w (grothendieckGroup C x W θ), (S.R : Set Ω) = LocalizedCoordinateRing w C π x' W θ ∧
      ∀ ψ : Ω, S.monomial ψ ↔ Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.LocalUniformizationReduction.Monomialization w C (LocalizedCoordinateRing w C π x' W θ) x' ψ := by
  have hm := maximalIdeal_eq_of hsh hP hadm
  have hrs := residueField_separable_chart p w C hp hS r s x W θ hsh ho π x' hadm
  obtain ⟨hr, hs', hd⟩ := chart_invariant p w C hp hS r s x W θ hsh ho
  have hP0 : ∏ i, x' i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => ne_zero_of_isAdmissible hsh.1.1 hadm i
  have hPpos : 0 < w (∏ i, x' i) := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hP0)
  have hP1 : w (∏ i, x' i) ≤ 1 := by rw [map_prod]; exact Finset.prod_le_one' fun i _ => (hadm.2.1 i).le
  have hx0 : chartCoordinate π x' ∈ valuationCenterSubset (BlowupChartRing w C π x' W θ) ∧ w (chartCoordinate π x') < 1 :=
    ⟨mem_center_of_mem (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl rfl)))),
      by rw [chartCoordinate, map_div₀]; exact (div_lt_one₀ hPpos).2 hadm.2.2.2⟩
  have hxm : ∀ i, x' i ∈ valuationCenterSubset (BlowupChartRing w C π x' W θ) ∧ w (x' i) < 1 := fun i =>
    ⟨mem_center_of_mem (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))), hadm.2.1 i⟩
  have hWm : ∀ l, W l ∈ valuationCenterSubset (BlowupChartRing w C π x' W θ) := fun l =>
    mem_center_of_mem (Algebra.subset_adjoin (Or.inl (Or.inr ⟨l, rfl⟩)))
  have hmax : ∀ f ∈ valuationCenterSubset (BlowupChartRing w C π x' W θ), w f < 1 → ∃ (ϖ : C) (a₀ a' : Ω) (a : Fin r → Ω) (b : Fin 0 → Ω),
      w (algebraMap C Ω ϖ) < 1 ∧ a₀ ∈ valuationCenterSubset (BlowupChartRing w C π x' W θ) ∧ a' ∈ valuationCenterSubset (BlowupChartRing w C π x' W θ) ∧
      (∀ i, a i ∈ valuationCenterSubset (BlowupChartRing w C π x' W θ)) ∧ (∀ j, b j ∈ valuationCenterSubset (BlowupChartRing w C π x' W θ)) ∧
      f = algebraMap C Ω ϖ * a₀ + a' * chartCoordinate π x' + ∑ i, a i * x' i + ∑ j, b j * (Fin.elim0 j : Ω) := by
    intro f hf hlt
    obtain ⟨ϖ, a₀, a', a, hϖ, ha₀, ha', ha, he⟩ := hm f hf hlt
    exact ⟨ϖ, a₀, a', a, Fin.elim0, hϖ, ha₀, ha', ha, fun j => j.elim0, by rw [he, Fin.sum_univ_zero, add_zero]⟩
  exact ⟨⟨r, 0, s, π, chartCoordinate π x', x', Fin.elim0, W, valuationCenterSubset (BlowupChartRing w C π x' W θ),
    ⟨BlowupChartRing w C π x' W θ, isAffine_chart hsh hadm, rfl⟩, hadm.2.2.1, lt_of_lt_of_le hadm.2.2.2 hP1, div_mul_cancel₀ _ hP0,
    hx0, hxm, fun j => j.elim0, hWm, hmax, isValueIndependent_chartCoordinates hsh hadm, fun P h1 h2 => hsh.2.1 P h1 h2, hrs, hr, hs', hd⟩,
    rfl, fun ψ => Iff.rfl⟩

theorem polynomial_eval_at (hp : p.Prime) (hS : SemistableReductionSetting p w C) {r s : ℕ} (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω)
    (hsh : IsSemistableShape w C x W θ) (ho : OrthogonalTheta w C x W θ) (hP : IsOrthogonalTheta w C x W θ) : LocalUniformizationAbove w (grothendieckGroup C x W θ) := by
  classical
  intro A hA Ψ hΨ
  obtain ⟨Φ, hΦ, hD⟩ := valueGroup_dense_chart p w C hp hS r s x W θ hsh ho A hA
  have hall : ∀ ψ ∈ Ψ ∪ Φ, ψ ∈ grothendieckGroup C x W θ ∧ ψ ≠ 0 := by
    intro ψ h
    rcases Finset.mem_union.1 h with h | h
    exacts [hΨ ψ h, hΦ ψ h]
  choose! Mf hMf using fun ψ (h : ψ ∈ Ψ ∪ Φ) => monomial_chart p w C hp hS r s x W θ hsh ho ψ (hall ψ h).1 (hall ψ h).2
  obtain ⟨π, x', hadm, hsee⟩ := chart_refinement p w C hp hS r s x W θ hsh ho ((Ψ ∪ Φ).biUnion Mf) (by
    intro m hm
    obtain ⟨ψ, hψ, hm'⟩ := Finset.mem_biUnion.1 hm
    exact (hMf ψ hψ).1 m hm')
  have hall' : ∀ ψ ∈ Ψ ∪ Φ, DetectsValuationCenter w C (LocalizedCoordinateRing w C π x' W θ) x' ψ := fun ψ hψ =>
    (hMf ψ hψ).2 π x' hadm (fun m hm => hsee m (Finset.mem_biUnion.2 ⟨ψ, hψ, hm⟩))
  obtain ⟨S, hR, hM⟩ := chart_eval_at hp hS hsh ho hP π x' hadm
  have hDen := hD π x' hadm (fun φ hφ => hall' φ (Finset.mem_union_right _ hφ))
  refine ⟨S, ⟨fun a ha => ?_, fun f hf => ?_⟩, fun ψ hψ => ?_⟩
  · show a ∈ (S.R : Set Ω)
    rw [hR]
    exact hDen.1 a ha
  · have hf' : f ∈ LocalizedCoordinateRing w C π x' W θ := by rw [← hR]; exact hf
    obtain ⟨b, hb, hbm, hfb⟩ := hDen.2 f hf'
    exact ⟨b, hb, (hM b).2 hbm, hfb⟩
  · obtain ⟨m1, m2, m3⟩ := hall' ψ (Finset.mem_union_left _ hψ)
    refine ⟨(hM ψ).2 m1, fun h => ?_, fun h => ?_⟩
    · show ψ ∈ (S.R : Set Ω)
      rw [hR]
      exact m2 h
    · obtain ⟨ϖ, hϖ, g, hg, hψg⟩ := m3 h
      refine ⟨ϖ, hϖ, g, ?_, hψg⟩
      show g ∈ (S.R : Set Ω)
      rw [hR]
      exact hg

end

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.HenselianCase.LocalReduction.ChartRefinement
