import Desingularization.SemistableReduction.StableCharts.ChartAtlas
import Desingularization.SemistableReduction.StableCharts.StableCharts
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization

def ExistsAtlasAdjoinGaussTuple : Prop := ∀ (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] [PerfectField k] [IsAlgClosed Ω]
  (w : Valuation Ω ℝ≥0) (K : IntermediateField k Ω) (N : ℕ) (a : Fin N → Ω), Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict w K) → HasLocalMonomialization w K →
  IsGaussTuple w K.val a 1 →
  ∃ (𝒜 : Atlas k (K ⊔ adjoin k (Set.range a) : IntermediateField k Ω) (Desingularization.restrict w _)) (e : 𝒜.ι ≃ MonomialChart w K),
    (∀ i f, f ∈ 𝒜.R i ↔ (f : Ω) ∈ localizationSetAtCenter w ((e i).R ⊔ Algebra.adjoin k (Set.range a))) ∧
    (∀ i x, x ∈ 𝒜.X i ↔ (x : Ω) ∈ Set.range (e i).x) ∧ ∀ i j, 𝒜.le i j ↔ (e i).IsDominatedBy (e j)

end Desingularization.SemistableReduction.FormalFlows
