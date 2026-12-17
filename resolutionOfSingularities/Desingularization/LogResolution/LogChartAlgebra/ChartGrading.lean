import Desingularization.LogResolution.LogChartAlgebra.IdealSpanIn
namespace Desingularization.LogResolution.BirationalAlgebra.IdealSpans
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.Patching.ResolutionConditions Desingularization.LogResolution.BirationalAlgebra Submodule
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def chartGrading {j} (G : Desingularization.LogRegularModels.TorusGrading k K j) (A : Subalgebra k K) (l : Lex (Fin j → ℤ)) : Submodule k A :=
  (G.pc (ofLex l)).comap A.val.toLinearMap

theorem mem_chartGrading_iff {j} {G : Desingularization.LogRegularModels.TorusGrading k K j} {A : Subalgebra k K} {l} {x : A} : x ∈ chartGrading G A l ↔ (x : K) ∈ G.pc (ofLex l) :=
  Iff.rfl

instance instGradedMonoidChartGrading {j} (G : Desingularization.LogRegularModels.TorusGrading k K j) (A : Subalgebra k K) : SetLike.GradedMonoid (chartGrading G A) where
  one_mem := by rw [mem_chartGrading_iff]; simpa using G.one
  mul_mem := fun i i' a b ha hb => by
    rw [mem_chartGrading_iff] at *
    simpa using G.mul _ _ _ _ ha hb

end Desingularization.LogResolution.BirationalAlgebra.IdealSpans
