import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelProperties
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory
namespace Desingularization.SemistableReduction.SchemeModels
open Desingularization.SemistableReduction.BallPresentations
universe u

namespace GradedFrames
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem trivialGrading_isInvariant (A : Subalgebra k K) : (Desingularization.SemistableReduction.SchemeModels.trivialGrading : _root_.Desingularization.LogRegularModels.TorusGrading k K 0).IsInvariant A := by
  intro x hx
  exact Submodule.mem_iSup_of_mem (0 : Fin 0 → ℤ) (Submodule.mem_inf.mpr ⟨Submodule.mem_top, hx⟩)
end GradedFrames

theorem existsInitialFrameOfModel (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (hVM : Desingularization.SemistableReduction.SchemeModels.IsVarietySpaceOfIntegrallyClosed k) (hRG : Desingularization.SemistableReduction.SchemeModels.GoodOfRegularUnitIdeal k) :
    Desingularization.SemistableReduction.SchemeModels.ExistsInitialFrameOfModel k := by
  intro K _ _ S _ M π hIC hcoh hP hreg
  have var : Desingularization.LogRegularModels.IsNormalVariety M.spaceOfStalks := hVM K S M hIC
  refine ⟨⟨M.spaceOfStalks, trivialGrading, π, var, ?_, hcoh, ?_, ?_⟩, rfl, rfl, ?_⟩
  · intro R hR
    obtain ⟨s, -, -, hchart, hcov⟩ := var.1
    have hR' := hR
    rw [hcov] at hR'
    obtain ⟨A, hAs, hRA⟩ := Set.mem_iUnion₂.mp hR'
    refine ⟨A, hchart A hAs, GradedFrames.trivialGrading_isInvariant A, hRA, ?_⟩
    rw [hcov]
    exact Set.subset_biUnion_of_mem hAs
  · intro A hA _ hsub
    obtain ⟨T, -, hTA, -, hT⟩ := hcoh A hA hsub
    exact ⟨T, hTA, fun f _ => ⟨0, Submodule.mem_top⟩, hT⟩
  · rintro R ⟨x, rfl⟩ h1
    exact hRG K M.spaceOfStalks π var _ ⟨x, rfl⟩ (hreg x h1) h1
  · rintro R ⟨x, rfl⟩
    exact hP x
end Desingularization.SemistableReduction.SchemeModels
