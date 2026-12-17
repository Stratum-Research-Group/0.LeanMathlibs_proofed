import Desingularization.SemistableReduction.Patching.TaylorCoeffsDegreeLE
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.FamilyResults
import Desingularization.FunctorialResolution.BlockChains.Patching.NormalizedBlowupCenter
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u

namespace TaylorCoeffSpan
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.TaylorCoeffSpan.isModelCenter_unique_isPoint_pullback_subset (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {j : ℕ} (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) {s J : Desingularization.LogRegularModels.IdealSheaf k K} (hs : F.IsAdmissibleIdeal F.X s) (hJ : F.IsAdmissibleIdeal F.X J)
    {w : Desingularization.LogRegularModels.SeminormPoint k K} (hw : w ∈ F.tube F.X) {R : Subalgebra k K} (hR : IsCenterOnNormalizedBlowup F s w R) :
    (∀ R', IsCenterOnNormalizedBlowup F s w R' → R' = R) ∧ IsPoint R ∧ Desingularization.LogRegularModels.pullback F.X F.π R ⊆ R ∧ Desingularization.LogRegularModels.pullback F.X J R ⊆ R := by
  have hW : F.IsNormalizedBlowupModel (Desingularization.LogRegularModels.normalizedBlowup F.X s) := ⟨s, hs, rfl⟩
  obtain ⟨R1, -, hu⟩ := L.model.centre hW hw
  have huniq : ∀ R', IsCenterOnNormalizedBlowup F s w R' → R' = R := fun R' h => (hu R' h).trans (hu R hR).symm
  have hdom : Desingularization.LogRegularModels.Dominates R R := ⟨le_rfl, subset_rfl⟩
  obtain ⟨hpt, -, hπ, -⟩ := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.NormalizedBlowupCharts.isPoint_and_pull_boundary_of_dominates L.base L.normalizedBlowupChartDescription F hs hs hR.1 hR.1 hdom
  refine ⟨huniq, hpt, hπ, ?_⟩
  obtain ⟨R0, h0, d0⟩ := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.NormalizedBlowupCharts.exists_dominated_of_mem_normalizedBlowup hR.1
  rw [Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.NormalizedBlowupCharts.pull_eq_spanIn_of_dominates L.base F.var h0 (L.base.pt hpt).1 d0 J]
  have hsub : J R0 ⊆ R0 := Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupModelProperties.subset_of_isIdealSheaf (Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupModelProperties.isOpenSubspace_self F.var) hJ.1 h0
  exact Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogOrder.spanIn_subset_of_subset fun x hx => d0.1 (hsub hx)

end TaylorCoeffSpan
end Desingularization.SemistableReduction.Cubes
