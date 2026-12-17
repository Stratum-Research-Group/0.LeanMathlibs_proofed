import Desingularization.SemistableReduction.SncBlowups.StarredIdeal
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.CutStratumFrameDefs
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.GaussPointPrincipalizationDefs
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableIdealSncNearClosure
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.SingularLocusIdeals
universe u

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableIdealSncNearClosure.isStable_oneIdeal {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hStrictlyStable : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StrictlyStableProperties k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) :
    A.IsStable oneIdeal := by
  refine (hStrictlyStable A).1 oneIdeal (hI.ops A.F.idl A.F.idl).2.2.2.2 ?_ (hStrictlyStable A).2.2.2.1
  intro R hR f hf
  exact mem_radical_of_mem (subset_of_isCoherentIdeal hV hI A.F.var A.F.idl hR hf) (subset_of_isCoherentIdeal hV hI A.F.var A.F.idl hR hf)

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

end
end Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableIdealSncNearClosure
