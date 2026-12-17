import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SupremumConditionsForAllBases
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

universe u

namespace IntegralClosureIdeal

theorem mem_integralClosureIdeal_of_mem {k K : Type u} [Field k] [Field K] [Algebra k K] {R : Subalgebra k K} {I : Set K} {x : K}
    (hx : x ∈ I) : x ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I := by
  refine ⟨1, fun i => if i = 1 then -x else 0, one_pos, fun i => ?_, by simp⟩
  by_cases h : i = 1
  · subst h
    simp only [if_true, pow_one]
    exact Submodule.neg_mem _ (Submodule.subset_span hx)
  · simp only [h, if_false]
    exact Submodule.zero_mem _

end IntegralClosureIdeal

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
