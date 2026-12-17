import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ValuationAtlas
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StableCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

def AtlasOfGaussExtension : Prop := ∀ (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] [PerfectField k] [IsAlgClosed Ω]
  (w : Valuation Ω ℝ≥0) (K : IntermediateField k Ω) (N : ℕ) (a : Fin N → Ω), IsRankOneValuedFunctionField k (restrictValuation w K) → HasMonomialLocalUniformization w K →
  IsGaussTuple w K.val a 1 →
  ∃ (𝒜 : ValuationAtlas k (K ⊔ adjoin k (Set.range a) : IntermediateField k Ω) (restrictValuation w _)) (e : 𝒜.ι ≃ ValuationChart w K),
    (∀ i f, f ∈ 𝒜.R i ↔ (f : Ω) ∈ localizationAtCenter w ((e i).R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (Set.range a))) ∧
    (∀ i x, x ∈ 𝒜.X i ↔ (x : Ω) ∈ Set.range (e i).x) ∧ ∀ i j, 𝒜.le i j ↔ (e i).IsRefinedBy (e j)

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
