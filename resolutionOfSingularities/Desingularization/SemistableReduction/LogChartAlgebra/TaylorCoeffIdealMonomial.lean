import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LogChartAlgebra.TaylorCoeffIdealSheaf
import Desingularization.SemistableReduction.LogChartAlgebra.ConjugateTaylorMap
import Desingularization.SemistableReduction.LogChartAlgebra.NormalizedBlowupMonomialChart
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

namespace TaylorCoeffSpans
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem boundary_subset_of_mem_frame {j : ℕ} (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) {R : Subalgebra k K} (hR : R ∈ F.X) : F.π R ⊆ R := by
  obtain ⟨⟨s, -, -, hs, hX⟩, -⟩ := F.var
  have hR' := hR
  rw [hX] at hR'
  simp only [Set.mem_iUnion] at hR'
  obtain ⟨A, hA, hRA⟩ := hR'
  have hAX : Desingularization.LogRegularModels.spec A ⊆ F.X := by
    rw [hX]
    exact Set.subset_biUnion_of_mem (u := fun A => Desingularization.LogRegularModels.spec A) hA
  obtain ⟨S, -, hSA, -, hS⟩ := F.idl A (hs A hA) hAX
  rw [hS R hRA]
  obtain ⟨p, -, rfl⟩ := hRA
  refine spanIn_subset fun x hx => ?_
  exact Algebra.subset_adjoin (Or.inl (hSA hx))

theorem pull_frame_subset {j : ℕ} (F : Desingularization.LogRegularModels.TorusInvariantPair k K j) (R : Subalgebra k K) : Desingularization.LogRegularModels.pullback F.X F.π R ⊆ R := by
  apply spanIn_subset
  rintro f ⟨R₀, hR₀, hdom, hf⟩
  exact hdom.1 (boundary_subset_of_mem_frame F hR₀ hf)

end TaylorCoeffSpans

end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
