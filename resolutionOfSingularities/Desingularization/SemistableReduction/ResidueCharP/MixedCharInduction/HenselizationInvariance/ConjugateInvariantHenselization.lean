import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.CompleteClosure
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.HenselizationInvariance.ConjugateInvariantSeparable
open IntermediateField
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.HenselizationConjugation.ConjugateInvariance
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations
open Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.ClosureInCompletion hiding isConjugateInvariantValuation_of_henselization_eq isConjugateInvariantValuation_of_isSeparable
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)
  (E : IntermediateField k Ω)

theorem isConjugateInvariantValuation_of_henselization_eq [IsAlgClosed Ω] (p : ℕ) [Fact p.Prime]
    (hE : henselization w E = (E : Set Ω)) : IsConjugateInvariantValuation w E := by
  by_cases htriv : ∀ c ∈ E, c ≠ 0 → w c = 1
  · exact isConjugateInvariantValuation_of_trivial htriv
  push Not at htriv
  obtain ⟨c, hc, hc0, hc1⟩ := htriv
  obtain ⟨x0, hx0, h1⟩ : ∃ x0 ∈ E, 1 < w x0 := by
    rcases lt_or_gt_of_ne hc1 with h | h
    · refine ⟨c⁻¹, inv_mem hc, ?_⟩
      have hpos : 0 < w c := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hc0)
      rw [map_inv₀]
      exact (one_lt_inv₀ hpos).2 h
    · exact ⟨c, hc, h⟩
  apply isConjugateInvariantValuation_of_isSeparable p
  intro a b ha hb
  have hai := ha.isIntegral
  have hbm : minpoly E b = minpoly E a :=
    (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hai) hb (minpoly.monic hai)).symm
  have hbs : IsSeparable E b := by
    rw [IsSeparable, hbm]
    exact ha
  have hma := minpoly_toCompletion_eq_map w E hE ha
  have hmb := minpoly_toCompletion_eq_map w E hE hbs
  rw [hbm] at hmb
  have hint : ∀ y : Ω, minpoly (closureInCompletion w E) (toCompletion w y) = (minpoly E a).map (toClosureInCompletion w E) →
      IsIntegral (closureInCompletion w E) (toCompletion w y) := by
    intro y hy
    by_contra h
    rw [minpoly.eq_zero h] at hy
    exact ((minpoly.monic hai).map (toClosureInCompletion w E)).ne_zero hy.symm
  exact (valuation_eq_of_minpoly_toCompletion_eq w E x0 hx0 h1 (hint a hma) (hint b hmb) (hma.trans hmb.symm)).symm

end Desingularization.SemistableReduction.MixedCharacteristicReduction.HenselizationConjugation.ConjugateInvariance
