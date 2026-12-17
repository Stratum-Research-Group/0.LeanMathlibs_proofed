import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.IntersectCompletion
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.RegularModelsInCompletion.MonomialOfDvdProductPow
open scoped NNReal IntermediateField
open IsLocalRing

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.AdicCompletionMembership

variable (p : ℕ) [Fact p.Prime]

section
variable {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

def boundaryCoordInCompletion {κ : Subfield Ω} {n : ℕ} {τ : Fin n → Ω} (d : RegularLocalChartData p w κ τ) : Fin d.r → completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d) :=
  fun i => ⟨((d.x i : d.R) : Ω), mem_adicCompletion_of_mem w _ (d.x i).2⟩

def paramInCompletion {κ : Subfield Ω} {n : ℕ} {τ : Fin n → Ω} (d : RegularLocalChartData p w κ τ) : Fin d.c → completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d) :=
  fun i => ⟨((d.y i : d.R) : Ω), mem_adicCompletion_of_mem w _ (d.y i).2⟩

def CompletionIsRegularInClosure {κ' : Subfield Ω} (K : IntermediateField κ' Ω) {κ : Subfield Ω} {n : ℕ} {τ : Fin n → Ω} (d : RegularLocalChartData p w κ τ) : Prop :=
  ∃ _ : IsRegularLocalRing (completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d)),
  IsAdicComplete (maximalIdeal (completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d))) (completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d)) ∧
  (∀ f : completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d), f ∈ maximalIdeal _ ↔ w (f : Ω) < 1) ∧
  Ideal.span (Set.range (Fin.append (boundaryCoordInCompletion p w d) (paramInCompletion p w d))) = maximalIdeal _ ∧
  ringKrullDim (completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d)) = d.r + d.c ∧
  (∀ i, Prime (boundaryCoordInCompletion p w d i)) ∧
  PBasisAndFrobeniusFiniteness.PSpansWithin p (adicCompletion w d.R.toSubring) (Fin.append (Fin.append (fun i => ((d.x i : d.R) : Ω))
    (fun i => ((d.y i : d.R) : Ω))) (fun i => ((d.W i : d.R) : Ω))) ∧
  adicCompletion w d.R.toSubring ⊆ (closureSubfield w (K : Set Ω) : Set Ω)

theorem isMonomialInCompletion_of_dvd_prod_boundaryCoord_pow {κ' : Subfield Ω} (K : IntermediateField κ' Ω) {κ : Subfield Ω} {n : ℕ} {τ : Fin n → Ω}
    (d : RegularLocalChartData p w κ τ) (hF : CompletionIsRegularInClosure p w K d) (δ : completionSubring w d.R.toSubring (regularLocalChartData_valuation_le_one d)) (N : ℕ)
    (h : δ ∣ (∏ i, boundaryCoordInCompletion p w d i) ^ N) : IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) (δ : Ω) :=
  Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.MonomialDivisors.isMonomialInCompletion_of_dvd_prod_pow w d.R.toSubring (regularLocalChartData_valuation_le_one d) (fun i => ((d.x i : d.R) : Ω))
    (fun i => mem_adicCompletion_of_mem w _ (d.x i).2) hF.2.2.2.2.2.1 (δ : Ω) δ.2 N h

end

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
