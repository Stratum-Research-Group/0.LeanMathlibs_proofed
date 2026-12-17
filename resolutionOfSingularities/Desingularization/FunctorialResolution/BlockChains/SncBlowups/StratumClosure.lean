import Desingularization.SemistableReduction.SncBlowups.StratumClosure
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.BoundaryIdealCut
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties
universe u

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.stratumClosureProperties_of_strictlyStableProperties {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k)
    (hS : SncLogCoordProperties k) (hSt : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StrictlyStableProperties k) : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StratumClosureProperties k := by
  intro A φ N E ξ r hP hξ hr
  obtain ⟨hsst, hst⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.isStrictlyStable_closureIdeal_of_isGenericPointOfStratum hB hV hI hS hSt A hP hξ hr
  obtain ⟨C2, β, hsnc2, hc2, hCr, -, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.exists_logCoordinates_of_isGenericPointOfStratum hB hV hI hS A hP hξ
  refine ⟨_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.ne_top_of_isSncLogCoord hS hV A hξ.1 C2 hsnc2 ⟨0, by omega⟩, hsst, hst, ?_, _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.exists_cutWithBoundaryIdeals hB hV hI hS A hP hξ⟩
  intro R hR hsR
  exact _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.isMonomialIdeal_closureIdeal hB hV hI hS A hξ.1 C2 hsnc2 hc2 hR hsR

end Desingularization.SemistableReduction.SingularLocusIdeals
