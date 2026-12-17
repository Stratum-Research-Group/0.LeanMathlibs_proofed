import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.TaylorCoefficientIdealCoherent
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ConjugateTaylorMap
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.NormalizedBlowupTaylorCoeffIdeal
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

namespace TaylorCoefficientIdeals
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem boundaryIdeal_subset_of_mem_space {j : ℕ} (F : TorusVarietyWithBoundary k K j) {R : Subalgebra k K} (hR : R ∈ F.X) : F.π R ⊆ R := by
  obtain ⟨⟨s, -, -, hs, hX⟩, -⟩ := F.var
  have hR' := hR
  rw [hX] at hR'
  simp only [Set.mem_iUnion] at hR'
  obtain ⟨A, hA, hRA⟩ := hR'
  have hAX : spec A ⊆ F.X := by
    rw [hX]
    exact Set.subset_biUnion_of_mem (u := fun A => spec A) hA
  obtain ⟨S, -, hSA, -, hS⟩ := F.idl A (hs A hA) hAX
  rw [hS R hRA]
  obtain ⟨p, -, rfl⟩ := hRA
  refine spanIn_subset fun x hx => ?_
  exact Algebra.subset_adjoin (Or.inl (hSA hx))

theorem pullback_boundaryIdeal_subset {j : ℕ} (F : TorusVarietyWithBoundary k K j) (R : Subalgebra k K) : pullback F.X F.π R ⊆ R := by
  apply spanIn_subset
  rintro f ⟨R₀, hR₀, hdom, hf⟩
  exact hdom.1 (boundaryIdeal_subset_of_mem_space F hR₀ hf)

end TaylorCoefficientIdeals

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
