import Foliation.Compat.Algebra.TubeSeparationBasic
import Desingularization.SemistableReduction.LogChartAlgebra.DvrPointsAndTubeTopology
import Desingularization.SemistableReduction.LogChartAlgebra.TubeSeparationByPowers
import Batteries.Tactic.Alias

set_option autoImplicit false
noncomputable section

end

noncomputable section
open scoped BigOperators
open Filter Topology
namespace Foliation.Compat.Algebra
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Torification Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Patching Desingularization.SemistableReduction.BirationalAlgebra Algebra
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]
theorem idealNorm_closure_add_powIdeal_eq_max (hv : NormalVarietyProperties k) (hi : CoherentIdealProperties k) (hp : SeminormPointProperties k) (hc : ClosureExtensionProperties k) {V : Model k K} {P : IdealSheaf k K}
    {A : Subalgebra k K} {f : K} {w : SeminormPoint k K} {x} (hVv : IsNormalVariety V) (hP : IsCoherentIdeal V P) (hA : IsAffineChart A)
    (hAV : spec A ⊆ V) (hfA : f ∈ A) (hf0 : f ≠ 0) (hxA : x ∈ spec A) (cx : w.HasCenter x) (M : ℕ) :
    idealNorm V (extendByClosure (spec A) (addIdeal (fun R => spanIn R {f}) (powIdeal P M))) w = max (w.v f) (idealNorm V P w ^ M) :=
  Desingularization.SemistableReduction.BirationalAlgebra.TubePointsSeparatedByIdealNorms.idealNorm_extendByClosure_eq_max
    hv hi hp hc hVv hP hA hAV hfA hf0 hxA cx M
