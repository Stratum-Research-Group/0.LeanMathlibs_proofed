import Desingularization.SemistableReduction.ValuedFields.Charts.ChartCoordinates
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.DualMonomialCharts.DualMonomialChartDerivations
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.DualMonomialChart
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem isDual_symm {K : IntermediateField k Ω} (C : LocalUniformization.MonomialChart w K) {θ : Ω} {G : Polynomial Ω}
    (h : C.IsStandard θ G) : Duality.IsDual C θ G := by
  obtain ⟨hm, hc, -, h0, h1, hR⟩ := h
  refine ⟨hm, hc, h0, h1, ?_⟩
  rw [hR]
  show valuationCenter w (C.base ⊔ Algebra.adjoin (valuationRing k w) {θ}) = _
  rw [Set.insert_eq, Algebra.adjoin_union, sup_comm]
  rfl

theorem dual_exists {K : IntermediateField k Ω} (C : LocalUniformization.MonomialChart w K) {θ : Ω} {G : Polynomial Ω}
    (h : C.IsStandard θ G) {d : C.Index → Derivation k K Ω} (hd : C.IsDual d) :
    (∀ i (f : K), (f : Ω) ∈ C.R → d i f ∈ C.R) ∧ (∀ i (f : K), (f : Ω) = C.x0 → d i f = Duality.distinguishedCoordDeriv C i) :=
  dual_spec K C θ G (isDual_symm C h) d hd

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.DualMonomialChart
