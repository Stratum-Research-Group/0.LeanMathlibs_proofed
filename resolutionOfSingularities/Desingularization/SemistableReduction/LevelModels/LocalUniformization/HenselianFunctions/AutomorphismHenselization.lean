import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StabilityProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ChartHenselization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.EqualizerField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CloseAutomorphismsOfHenselization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StableUnderToricRefinement
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ToricHenselizationProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ProductChartsResidueCoordinates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AdjoinParamsMonomials
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.HenselizationField
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselizationSubalgebra
namespace HenselizationAutomorphisms
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem mem_henselization_adjoinParams_of_mem {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {f : Ω} (hf : f ∈ K) :
    f ∈ henselization (normValuation Ω) (adjoinParams K a) :=
  BallNormStability.mem_henselization_of_mem _ f ((le_sup_left : K ≤ adjoinParams K a) hf)

theorem aut_mem_henselization {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} (Φ : ParameterFamily K a) {f : Ω} (hf : f ∈ K) :
    Φ.g f ∈ henselization (normValuation Ω) (adjoinParams K a) := by
  have h : Φ.g f ∈ Φ.g '' henselization (normValuation Ω) (adjoinParams K a) := ⟨f, mem_henselization_adjoinParams_of_mem hf, rfl⟩
  rwa [Φ.hens_eq] at h

theorem aut_symm_mem_henselization {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} (Φ : ParameterFamily K a) {f : Ω} (hf : f ∈ K) :
    Φ.g.symm f ∈ henselization (normValuation Ω) (adjoinParams K a) :=
  Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushTowerOverChart.LetterActions.aut_symm_mem_henselization Φ (mem_henselization_adjoinParams_of_mem hf)

end HenselizationAutomorphisms
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
