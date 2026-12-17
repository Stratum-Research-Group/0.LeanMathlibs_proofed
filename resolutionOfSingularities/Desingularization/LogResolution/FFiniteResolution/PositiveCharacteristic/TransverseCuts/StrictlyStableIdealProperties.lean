import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.StableIdealOperations
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.StrictlyStableIdealProperties
universe u

theorem strictlyStableIdealProperties_of_stableIdealClosure {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k)
    (hIc : IntegralClosureProperties k) (hM : ModelProperties k) (hK : PreservationProperties k) (hT : TorusPresentationProperties k) (hStableIdealClosureProperties : GlobalPresentations.StableIdealClosureProperties k) : StrictlyStableIdealProperties k := by
  intro A
  refine ⟨fun J hJ hc hs => isStable_of_isStrictlyStable hI hIc hT A hJ hc hs,
    fun J h => isStrictlyStable_integralClosureIdeal_radicalIdeal hB hV hI hIc hM hK hT hStableIdealClosureProperties A J h,
    fun J hJ => isStrictlyStable_of_isStable hT A hJ.1 fun R hR => (integralClosureIdeal_eq_of_isPrincipalAt hB hV hIc A hR (hJ.2 R hR)).subset,
    fun R hR p hp => preserves_subalgebra_of_mem_space hB hV hK hT A R hR p hp,
    fun I J hI' hJ' => isStrictlyStable_mulIdeal_addIdeal_powIdeal hB hV hK hT A I J hI' hJ',
    fun r E hE R hR p hp => preserves_spanIn hK p.τ (preserves_subalgebra_of_mem_space hB hV hK hT A R hR p hp)
      (preserves_iUnion fun i => hE i R hR p hp),
    fun ξ hξ hN => isStrictlyStable_closureIdeal hB hV hK hT A ξ hξ hN,
    fun ξ hξ J hJ hsub hrad => isStrictlyStable_closureIdeal hB hV hK hT A ξ hξ fun p hp => ?_,
    fun ξ hξ hs hπ => isStable_closureIdeal hV hI hIc hT A ξ hξ hs hπ,
    fun J hJ hs => ⟨isHomogeneousIdeal_of_isStrictlyStable hT A hJ hs, fun M => ?_⟩⟩
  · rw [← hrad]
    exact hK.krad p.τ (preserves_subalgebra_of_mem_space hB hV hK hT A ξ hξ p hp) hsub
      fun f hf d => mem_radicalIn_of_mem (hsub (hJ ξ hξ p hp f hf d)) (hJ ξ hξ p hp f hf d)
  · have hP : IsCoherentIdeal A.space (powIdeal A.F.π M) := (hI.ops A.F.idl A.F.idl).2.2.1 M
    have hπs := isStrictlyStable_boundaryIdeal hB hV hI hIc hT A
    refine isStable_of_isStrictlyStable hI hIc hT A (hI.ops hJ hP).2.1 ?_
      (isStrictlyStable_mulIdeal_addIdeal_powIdeal hB hV hK hT A J _ hs ((isStrictlyStable_mulIdeal_addIdeal_powIdeal hB hV hK hT A _ _ hπs hπs).2.2 M)).2.1
    intro R hR f hf
    have hfR : f ∈ R := (hI.at_pt (isOpenIn_self hV A.F.var) A.F.idl hR).1 hf
    exact ⟨hfR, M, Submodule.subset_span (Submodule.subset_span
      (Or.inr (Submodule.pow_mem_pow _ (Submodule.subset_span hf) M)))⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
