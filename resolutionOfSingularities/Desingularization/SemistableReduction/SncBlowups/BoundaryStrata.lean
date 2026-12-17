import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SncBlowups.StrataMinimalPrimes
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties
universe u

theorem boundaryStrataProperties_of_krullProperty {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k)
    (hK : KrullProperty k) (hS : SncLogCoordProperties k) (hSt : StrictlyStableProperties k) : BoundaryStrataProperties k := by
  intro A φ hφ hsncφ
  have hφI : Desingularization.LogRegularModels.IsCoherentIdeal A.space φ := hφ.1.1
  refine ⟨exists_isSncOffLocus hB hV hI hS hK hSt A φ hφ hsncφ, finite_setOf_isGenericPointOfStratum hB hV hI hS hK A hφI hsncφ, ?_, ?_⟩
  · intro ξ r r' h h'
    exact rank_eq_of_isGenericPointOfStratum hB hV hS A h h'
  · intro R hR h1 C hsnc
    exact exists_isGenericPointOfStratum_latticeRank hB hV hI hS A hφI hsncφ hR h1 C hsnc

end Desingularization.SemistableReduction.SingularLocusIdeals
