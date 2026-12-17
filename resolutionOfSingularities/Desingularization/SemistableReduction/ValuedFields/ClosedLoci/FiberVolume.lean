import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.FiberOfCenter
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics

theorem fiber_cycles_eq {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] : valuationCompatibleFiber k p := by
  intro L P _ _ _ _ _ n η Φ hVC
  exact ⟨fun t ht => FiberBaseChange.isFiber_of_center hVC t (Set.range t) Set.subset_union_right ht.2,
    fun j b y hrel hb => FiberBaseChange.fiber_cases hVC j b y hrel hb⟩

theorem fiber_volume_eq {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] : fiberVolume k p := by
  intro L P _ _ _ _ _ m B y η Ψ _ hrel hfib
  refine ⟨fun Q _ _ _ i hi => FiberBaseChange.fiber_baseChange hfib Q i hi,
    fun y' hy' => FiberBaseChange.fiber_independent hfib hy', fun Ψ' hc => FiberBaseChange.fiber_volume hfib Ψ' hc,
    fun hB Φ hVC => ?_⟩
  subst hB
  exact FiberBaseChange.fiber_eq_of_center hfib hrel Φ hVC

end Desingularization.SemistableReduction.RegularModels.HullDynamics
