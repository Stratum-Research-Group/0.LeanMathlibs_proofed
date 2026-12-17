import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.FunctionFieldModelProperties
open AlgebraicGeometry CategoryTheory
namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u

namespace TrivialGrading
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isGradedSubalgebra_trivialGrading (A : Subalgebra k K) : (trivialGrading : TorusGrading k K 0).IsGradedSubalgebra A := by
  intro x hx
  exact Submodule.mem_iSup_of_mem (0 : Fin 0 → ℤ) (Submodule.mem_inf.2 ⟨Submodule.mem_top, hx⟩)
end TrivialGrading

theorem existsInitialFrameOfNormalModel (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hVM : IsVarietyOfIntegrallyClosedStalks k) (hRG : GoodOfRegularOfOneMem k) :
    ExistsInitialFrameOfNormalModel k := by
  intro K _ _ S _ M π hic hI hpr hreg
  have hvar : IsNormalSeparatedVariety M.space := hVM K S M hic
  obtain ⟨s, -, -, hch, hW⟩ := hvar.1
  refine ⟨{ X := M.space, G := trivialGrading, π := π, var := hvar, inv := ?_, idl := hI, πinv := ?_, reg := ?_ },
    rfl, rfl, ?_⟩
  · intro R hR
    have hR' : R ∈ ⋃ A ∈ s, spec A := hW ▸ hR
    simp only [Set.mem_iUnion] at hR'
    obtain ⟨A, hA, hRA⟩ := hR'
    refine ⟨A, hch A hA, TrivialGrading.isGradedSubalgebra_trivialGrading A, hRA, ?_⟩
    show spec A ⊆ M.space
    rw [hW]
    exact Set.subset_biUnion_of_mem (u := spec) hA
  · intro A hA _ hsub
    obtain ⟨S0, -, hSA, -, hJ⟩ := hI A hA hsub
    exact ⟨S0, hSA, fun _ _ => ⟨0, Submodule.mem_top⟩, hJ⟩
  · rintro R ⟨x, rfl⟩ h1
    exact hRG K M.space π hvar (M.stalkSubalgebra x) ⟨x, rfl⟩ (hreg x h1) h1
  · rintro R ⟨x, rfl⟩
    exact hpr x
end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
