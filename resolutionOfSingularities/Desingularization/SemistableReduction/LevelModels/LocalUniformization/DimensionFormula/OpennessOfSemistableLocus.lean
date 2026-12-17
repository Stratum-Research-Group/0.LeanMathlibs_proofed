import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.SemistabilityOfLogCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

namespace OpennessOfGoodLocus
theorem isOpenSubspace_setOf_isSemistableAt {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] (hB : SpecLocalizationProperties vk) (hGC : LogChartNearGoodPoint vk)
    (hCS : JacobianParameters.ExistsParametersWithUnitJacobian vk) (hMo : ModelProperties vk) {j : ℕ} {F : EquivariantVarietyWithBoundary vk K j}
    {W : ModelSpace vk K} (hW : F.IsAdmissibleBlowup W) : IsOpenSubspace {R ∈ W | IsSemistableAt (pullback F.X F.π) R} W := by
  obtain ⟨-, hInv, -, ⟨hI, -, -⟩, -⟩ := hMo.var hW
  refine ⟨fun R h => h.1, fun R hR => ?_⟩
  obtain ⟨A, hA, -, hRA, hAW⟩ := hInv R hR.1
  obtain ⟨S, hSf, hSA, -, hSp⟩ := hI A hA hAW
  obtain ⟨C, hCQ⟩ := hR.2
  have hQ' : (∀ q, q ∈ C.monoid) ∨ ∃ ϖ : k, ϖ ≠ 0 ∧ vk ϖ < 1 ∧
      ∀ q : k × (Fin C.r → ℤ), q ∈ C.monoid ↔ vk q.1 ≤ 1 ∧ ∀ i, vk (q.1 * ϖ ^ q.2 i) ≤ 1 := by
    rcases hCQ with h | h
    · refine Or.inl fun q s => ?_
      have := s.2
      omega
    · exact Or.inr h
  obtain ⟨s, hs, hu, a₀, hL⟩ := hGC K _ A R hA hRA ⟨S, hSf, hSA, hSp⟩ C
  obtain ⟨hc, hsp⟩ := hB.away_chart hA hs hu.2.1
  refine ⟨away A s, hc, by rw [hsp]; exact ⟨hRA, hu⟩, fun R0 h0 => ⟨?_, isSemistableAt_of_isLogChart hCS hL hQ' h0⟩⟩
  rw [hsp] at h0
  exact hAW h0.1
end OpennessOfGoodLocus

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
