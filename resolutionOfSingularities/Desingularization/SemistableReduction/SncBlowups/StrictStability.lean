import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SncBlowups.StrictlyStableIdeals
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.SingularLocusIdeals.StrictlyStableProperties
universe u

theorem strictlyStableProperties_of_stableIdealClosureProperties {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k)
    (hIc : IntegralClosureProperties k) (hM : NormalizedBlowupModelProperties k) (hK : CoeffPreservationProperties k) (hT : HasTorusPresentations k) (hStableIdealClosure : BallPresentations.StableIdealClosureProperties k) : StrictlyStableProperties k := by
  intro A
  refine ⟨fun J hJ hc hs => isStable_of_isStrictlyStable hI hIc hT A hJ hc hs,
    fun J h => isStrictlyStable_integralClosureIdeal_radicalIdeal hB hV hI hIc hM hK hT hStableIdealClosure A J h,
    fun J hJ => isStrictlyStable_of_isStable_of_integrallyClosed hT A hJ.1 fun R hR => (integralClosureIdeal_eq_of_isPrincipalAt hB hV hIc A hR (hJ.2 R hR)).subset,
    fun R hR p hp => preservesCoeffs_torus_or_presentationsAt hB hV hK hT A R hR p hp,
    fun I J hI' hJ' => isStrictlyStable_mul_add_pow hB hV hK hT A I J hI' hJ',
    fun r E hE R hR p hp => preservesCoeffs_spanIn hK p.τ (preservesCoeffs_torus_or_presentationsAt hB hV hK hT A R hR p hp)
      (preservesCoeffs_iUnion fun i => hE i R hR p hp),
    fun ξ hξ hN => isStrictlyStable_closureIdeal_of_preservesCoeffs hB hV hK hT A ξ hξ hN,
    fun ξ hξ J hJ hsub hrad => isStrictlyStable_closureIdeal_of_preservesCoeffs hB hV hK hT A ξ hξ fun p hp => ?_,
    fun ξ hξ hs hπ => isStable_closureIdeal_of_isStrictlyStable hV hI hIc hT A ξ hξ hs hπ,
    fun J hJ hs => ⟨isInvariantIdeal_of_isStrictlyStable hT A hJ hs, fun M => ?_⟩⟩
  · rw [← hrad]
    exact hK.krad p.τ (preservesCoeffs_torus_or_presentationsAt hB hV hK hT A ξ hξ p hp) hsub
      fun f hf d => mem_radical_of_mem (hsub (hJ ξ hξ p hp f hf d)) (hJ ξ hξ p hp f hf d)
  · have hP : Desingularization.LogRegularModels.IsCoherentIdeal A.space (powIdeal A.F.π M) := (hI.ops A.F.idl A.F.idl).2.2.1 M
    have hπs := isStrictlyStable_boundaryIdeal hB hV hI hIc hT A
    refine isStable_of_isStrictlyStable hI hIc hT A (hI.ops hJ hP).2.1 ?_
      (isStrictlyStable_mul_add_pow hB hV hK hT A J _ hs ((isStrictlyStable_mul_add_pow hB hV hK hT A _ _ hπs hπs).2.2 M)).2.1
    intro R hR f hf
    have hfR : f ∈ R := (hI.at_pt (isOpenSubspace_self hV A.F.var) A.F.idl hR).1 hf
    exact ⟨hfR, M, Submodule.subset_span (Submodule.subset_span
      (Or.inr (Submodule.pow_mem_pow _ (Submodule.subset_span hf) M)))⟩

end Desingularization.SemistableReduction.SingularLocusIdeals
