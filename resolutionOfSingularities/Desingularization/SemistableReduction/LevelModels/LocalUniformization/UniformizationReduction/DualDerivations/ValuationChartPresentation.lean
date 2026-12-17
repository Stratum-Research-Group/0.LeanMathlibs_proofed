import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.ChartNotions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.DualDerivations.DualDerivationIntegrality
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.DualDerivationBasis
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem isStandardEtalePresentation_of_valuationChart {K : IntermediateField k Ω} (C : ValuationChartsAndHenselization.ValuationChart w K) {θ : Ω} {G : Polynomial Ω}
    (h : C.IsStandardEtalePresentation θ G) : StandardEtaleChart.IsStandardEtalePresentation C θ G := by
  obtain ⟨hm, hc, -, h0, h1, hR⟩ := h
  refine ⟨hm, hc, h0, h1, ?_⟩
  rw [hR]
  show localizationAtCenter w (C.baseAlgebra ⊔ Algebra.adjoin (groundValuationRing k w) {θ}) = _
  rw [Set.insert_eq, Algebra.adjoin_union, sup_comm]
  rfl

theorem isDualDerivationBasis_mem_ring_and_apply_complementCoord {K : IntermediateField k Ω} (C : ValuationChartsAndHenselization.ValuationChart w K) {θ : Ω} {G : Polynomial Ω}
    (h : C.IsStandardEtalePresentation θ G) {d : C.CoordinateIndex → Derivation k K Ω} (hd : C.IsDualDerivationBasis d) :
    (∀ i (f : K), (f : Ω) ∈ C.R → d i f ∈ C.R) ∧ (∀ i (f : K), (f : Ω) = C.x0 → d i f = StandardEtaleChart.dualDerivationComplementCoord C i) :=
  dualDerivationMapsRingOfStandardEtale K C θ G (isStandardEtalePresentation_of_valuationChart C h) d hd

end Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.DualDerivationBasis
