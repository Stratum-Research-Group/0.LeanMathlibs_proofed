import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.RegularModelsInCompletion.SubalgebraLocalizingToRegularModel
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ClosedBallIdeal
open scoped NNReal IntermediateField
open IsLocalRing

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership

variable (p : ℕ) [Fact p.Prime] (Ω : Type u) [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

theorem mem_maximalIdeal_completionSubring_iff {κ : Subfield Ω} {n : ℕ} {τ : Fin n → Ω} (d : RegularLocalChartData p w κ τ)
    [IsLocalRing (completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d))] (f : completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d)) :
    f ∈ maximalIdeal _ ↔ w (f : Ω) < 1 := by
  rw [mem_maximalIdeal, mem_nonunits_iff]
  have hle : w (f : Ω) ≤ 1 := valuation_le_one_of_mem_adicCompletion w _ (regularLocalChartData_valuation_le_one d) f.2
  constructor
  · intro hnu
    refine lt_of_le_of_ne hle fun h1 => hnu ?_
    have hinv : (f : Ω)⁻¹ ∈ adicCompletion w d.R.toSubring := ClosedBallIdeal.inv_mem_adicCompletion w (regularLocalChartData_inv_mem_of_valuation_eq_one d) f.2 h1
    have hf0 : (f : Ω) ≠ 0 := by
      intro h0
      rw [h0, map_zero] at h1
      exact zero_ne_one h1
    have he : f * ⟨_, hinv⟩ = 1 := Subtype.ext (by
      show (f : Ω) * (f : Ω)⁻¹ = 1
      exact mul_inv_cancel₀ hf0)
    exact IsUnit.of_mul_eq_one _ he
  · intro hlt hu
    obtain ⟨g, hg⟩ := hu.exists_right_inv
    have hg' : (f : Ω) * (g : Ω) = 1 := congrArg Subtype.val hg
    have hgle : w (g : Ω) ≤ 1 := valuation_le_one_of_mem_adicCompletion w _ (regularLocalChartData_valuation_le_one d) g.2
    have key : w ((f : Ω) * (g : Ω)) < 1 := by
      rw [map_mul]
      exact (mul_le_of_le_one_right zero_le hgle).trans_lt hlt
    rw [hg', map_one] at key
    exact lt_irrefl _ key

def CompletionIsRegularWithCoords {κ : Subfield Ω} {n : ℕ} {τ : Fin n → Ω} (d : RegularLocalChartData p w κ τ) : Prop :=
  ∃ _ : IsRegularLocalRing (completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d)),
  IsAdicComplete (maximalIdeal (completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d))) (completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d)) ∧
  Ideal.span (Set.range (Fin.append (boundaryCoordInCompletion p w d) (paramInCompletion p w d))) = maximalIdeal _ ∧
  ringKrullDim (completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d)) = d.r + d.c ∧
  (∀ i, Prime (boundaryCoordInCompletion p w d i)) ∧
  PBasisAndFrobeniusFiniteness.PSpansWithin p (adicCompletion w d.R.toSubring) (Fin.append (Fin.append (fun i => ((d.x i : d.R) : Ω))
    (fun i => ((d.y i : d.R) : Ω))) (fun i => ((d.W i : d.R) : Ω)))

def CompletionIsRegularWithCoordsOfIsComplete : Prop :=
  ThickLocalUniformization.IsCompleteValuation w →
  ∀ (κ : Subfield Ω) (K : IntermediateField κ Ω), ThickLocalUniformization.IsFFinite κ p → Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w K) → ThickLocalUniformization.IsThick p (Desingularization.restrict w K) →
    ∀ (A₀ : Subalgebra κ K), A₀.FG → (∀ f : K, ∃ a ∈ A₀, ∃ b ∈ A₀, f = a / b) → (∀ g ∈ A₀, w (g : Ω) ≤ 1) →
    ∀ (N : ℕ) (τ : Fin N → K) (d : RegularLocalChartData p w κ (fun i => (τ i : Ω))), (∀ i, τ i ∈ A₀) → ThickLocalUniformization.IsPBasis p τ →
      (∀ g ∈ A₀, (g : Ω) ∈ adicCompletion w d.R.toSubring) → CoordsIsPBasisOfClosure p w K d → HasRankAndResidueCoords p w K d →
      (∀ f ∈ d.R, f ∈ monomialFractionClosure w ((A₀.map K.val : Subalgebra κ Ω) : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω))) →
      CompletionIsRegularWithCoords p Ω w d

variable {p Ω w}

theorem completionIsRegularWithValuationMaxIdeal_of_withCoords {κ : Subfield Ω} {n : ℕ} {τ : Fin n → Ω} (d : RegularLocalChartData p w κ τ) (h : CompletionIsRegularWithCoords p Ω w d) :
    CompletionIsRegularWithValuationMaxIdeal p Ω w d := by
  obtain ⟨i1, h1, h3, h4, h5, h6⟩ := h
  exact ⟨i1, h1, mem_maximalIdeal_completionSubring_iff p Ω w d, h3, h4, h5, h6⟩

theorem completionIsRegularWithValuationMaxIdealOfIsComplete_of_withCoords (h : CompletionIsRegularWithCoordsOfIsComplete p Ω w) : CompletionIsRegularWithValuationMaxIdealOfIsComplete p Ω w := by
  intro hc κ K hκ hK hth A₀ hfg hfr hle N τ d hτ hpb hA hsp hrk hD
  exact completionIsRegularWithValuationMaxIdeal_of_withCoords d (h hc κ K hκ hK hth A₀ hfg hfr hle N τ d hτ hpb hA hsp hrk hD)

theorem regularModelLocalization_of_withCoords_of_existsSubalgebra (hc : ThickLocalUniformization.IsCompleteValuation w) (h1 : CompletionIsRegularWithCoordsOfIsComplete p Ω w) (h2 : ExistsApproximatingSubalgebra p Ω w)
    (h3 : ExistsSubalgebraLocalizingToRegularModel p Ω w) : RegularModelLocalizationOfIntersectCompletion p Ω w :=
  regularModelLocalization_of_existsSubalgebraLocalizing hc (completionIsRegularWithValuationMaxIdealOfIsComplete_of_withCoords h1) h2 h3

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
