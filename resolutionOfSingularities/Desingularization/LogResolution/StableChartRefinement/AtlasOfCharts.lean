import Desingularization.LogResolution.StableChartRefinement.ChartAtlas
import Desingularization.LogResolution.StableChartRefinement.StableChartsCofinal
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization

def ExistsAtlasOfCharts : Prop := ∀ (k Ω : Type u) [Field k] [Field Ω] {κg : Subfield Ω} [Algebra k Ω] [Desingularization.LogResolution.IsPerfectPrimeField k] [IsAlgClosed Ω]
  (w : Valuation Ω ℝ≥0) (K : IntermediateField k Ω) (N : ℕ) (a : Fin N → Ω), (∃ A, IsAffineModel κg w K A) → HasLocalMonomialization κg w K →
  IsFull w K → IsGaussTuple w K.val a 1 →
  ∃ (𝒜 : ChartAtlas k (K ⊔ adjoin k (Set.range a) : IntermediateField k Ω) (Desingularization.restrict w _)) (e : 𝒜.ι ≃ {C : ValuationChart w K // C.IsCenterOfFiniteType κg}),
    (∀ i f, f ∈ 𝒜.R i ↔ (f : Ω) ∈ centerLocalization w ((e i).1.R ⊔ Algebra.adjoin k (Set.range a))) ∧
    (∀ i x, x ∈ 𝒜.X i ↔ (x : Ω) ∈ Set.range (e i).1.x) ∧ (∀ i j, 𝒜.le i j ↔ (e i).1.IsDominatedBy (e j).1) ∧
    ∀ c, c ∈ 𝒜.gr ↔ (c : Ω) ∈ κg

end Desingularization.LogResolution.PushedBall
