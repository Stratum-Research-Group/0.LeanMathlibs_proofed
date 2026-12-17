import Desingularization.SemistableReduction.SncBlowups.StrictStability
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.StrictlyStableIdeals
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.SingularLocusIdeals.StrictlyStableProperties
universe u

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.strictlyStableProperties_of_stableIdealClosureProperties {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k)
    (hIc : IntegralClosureProperties k) (hM : NormalizedBlowupModelProperties k) (hK : CoeffPreservationProperties k) (hT : HasTorusPresentations k) (hStableIdealClosure : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.StableIdealClosureProperties k) : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StrictlyStableProperties k := by
  intro A
  refine ⟨fun J hJ hc hs => _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StrictlyStableProperties.isStable_of_isStrictlyStable hI hIc hT A hJ hc hs,
    fun J h => _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StrictlyStableProperties.isStrictlyStable_integralClosureIdeal_radicalIdeal hB hV hI hIc hM hK hT hStableIdealClosure A J h,
    fun J hJ => _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StrictlyStableProperties.isStrictlyStable_of_isStable_of_integrallyClosed hT A hJ.1 fun R hR => (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StrictlyStableProperties.integralClosureIdeal_eq_of_isPrincipalAt hB hV hIc A hR (hJ.2 R hR)).subset,
    fun R hR p hp => _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StrictlyStableProperties.preservesCoeffs_torus_or_presentationsAt hB hV hK hT A R hR p hp,
    fun I J hI' hJ' => _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StrictlyStableProperties.isStrictlyStable_mul_add_pow hB hV hK hT A I J hI' hJ',
    fun r E hE R hR p hp => preservesCoeffs_spanIn hK p.τ (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StrictlyStableProperties.preservesCoeffs_torus_or_presentationsAt hB hV hK hT A R hR p hp)
      (preservesCoeffs_iUnion fun i => hE i R hR p hp),
    fun ξ hξ hN => _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StrictlyStableProperties.isStrictlyStable_closureIdeal_of_preservesCoeffs hB hV hK hT A ξ hξ hN,
    fun ξ hξ J hJ hsub hrad => _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StrictlyStableProperties.isStrictlyStable_closureIdeal_of_preservesCoeffs hB hV hK hT A ξ hξ fun p hp => ?_,
    fun ξ hξ hs hπ => _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StrictlyStableProperties.isStable_closureIdeal_of_isStrictlyStable hV hI hIc hT A ξ hξ hs hπ,
    fun J hJ hs => ⟨_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StrictlyStableProperties.isInvariantIdeal_of_isStrictlyStable hT A hJ hs, fun M => ?_⟩⟩
  · rw [← hrad]
    exact hK.krad p.τ (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StrictlyStableProperties.preservesCoeffs_torus_or_presentationsAt hB hV hK hT A ξ hξ p hp) hsub
      fun f hf d => mem_radical_of_mem (hsub (hJ ξ hξ p hp f hf d)) (hJ ξ hξ p hp f hf d)
  · have hP : Desingularization.LogRegularModels.IsCoherentIdeal A.space (powIdeal A.F.π M) := (hI.ops A.F.idl A.F.idl).2.2.1 M
    have hπs := _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StrictlyStableProperties.isStrictlyStable_boundaryIdeal hB hV hI hIc hT A
    refine _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StrictlyStableProperties.isStable_of_isStrictlyStable hI hIc hT A (hI.ops hJ hP).2.1 ?_
      (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StrictlyStableProperties.isStrictlyStable_mul_add_pow hB hV hK hT A J _ hs ((_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StrictlyStableProperties.isStrictlyStable_mul_add_pow hB hV hK hT A _ _ hπs hπs).2.2 M)).2.1
    intro R hR f hf
    have hfR : f ∈ R := (hI.at_pt (isOpenSubspace_self hV A.F.var) A.F.idl hR).1 hf
    exact ⟨hfR, M, Submodule.subset_span (Submodule.subset_span
      (Or.inr (Submodule.pow_mem_pow _ (Submodule.subset_span hf) M)))⟩

end Desingularization.SemistableReduction.SingularLocusIdeals
