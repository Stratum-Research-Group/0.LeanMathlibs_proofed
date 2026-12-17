import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.StratumDescentLogCoordinates
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LevelStratumIdeal
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.LogCoordDescent
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.DiscreteSubfieldLevels
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.CommutativeAlgebraAtLevels

open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
universe u

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem uniformizerForm_mem_stratum (L : FunctionFieldForm g K) (A : Subalgebra L.valuation.integer L.FormField) : L.uniformizerForm ∈ A :=
  A.algebraMap_mem (⟨L.subfieldUniformizer, L.lt.le⟩ : L.valuation.integer)

theorem isGoodModel_spec_restrictSubalgebra [CharZero g.Eb] (h : PropertiesAtAllLevels g) (L : FunctionFieldForm g K) (S : Subalgebra L.valuation.integer L.FormField) (hpt : IsPoint S)
    (C' : LogCoordinates S (L.uniformizerIdeal S)) {η : Subalgebra L.valuation.integer L.FormField} (hηspec : η ∈ spec S) : HasLogCoordinates L.uniformizerIdeal η := by
  have hB := h.specLocalizationProperties L.toDiscreteSubfieldOver
  obtain ⟨A₀, hA₀, hRA₀⟩ := hpt
  have hGen : IsGeneratedOn A₀ L.uniformizerIdeal {L.uniformizerForm} := ⟨Set.singleton_subset_iff.2 (uniformizerForm_mem_stratum L A₀), fun _ _ => rfl⟩
  obtain ⟨s, hsA, hsU, a₀, hLC⟩ := LogChartAxioms.logChartNearGoodPoint L.valuation (h.openE L.toDiscreteSubfieldOver) (h.inf L.toDiscreteSubfieldOver) L.FormField L.uniformizerIdeal A₀ S hA₀ hRA₀
    ⟨{L.uniformizerForm}, Set.finite_singleton _, hGen⟩ C'
  have hA := hB.away_chart hA₀ hsA hsU.2.1
  have hRA : S ∈ spec (away A₀ s) := by rw [hA.2]; exact ⟨hRA₀, hsU⟩
  obtain ⟨C'', -⟩ := LogChartAxioms.pointsOfLogChartGood L.valuation (h.openE L.toDiscreteSubfieldOver) (h.inf L.toDiscreteSubfieldOver) L.FormField L.uniformizerIdeal _ _ _ _ C'.e C'.monoid C'.y C'.W a₀ hLC η
    (hB.trans hRA hηspec)
  exact ⟨C''⟩

end
end Desingularization.SemistableReduction.LevelIdeals
