import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.SpanInMembership
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BlowupChainLifting
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

variable (k : Type u) [Field k]

theorem monomialIdealStrictlyStable (hChF : ChainProperties k) (hModel : ModelProperties k) (hVar : VarietyProperties k) (hKeep : PreservationProperties k) :
    CubeVariables.ResolutionPredicates.MonomialIdealStrictlyStable k := by
  intro K _ _ j F W c V J _ hW hVW hmono m hm R hR p hp f hf
  have hRW : R ∈ W := hVW.1 hR
  have hWv := hModel.var hW
  have hWW : IsOpenIn W W := isOpenIn_self hVar hWv.1
  have hmem : IsMember c R p := Or.inr ⟨m, hm, hp⟩
  have hpiF := (hChF.pi c hW hWW hWv.2.1).2 R hRW p hmem
  have hkeep := (hChF.mapsCoeffsInto_of_isMember c hWv.1 hWv.2.1 hRW hmem).1
  have hJ := hmono R hR
  rw [hJ] at hf ⊢
  refine hKeep.kspan p.τ hkeep ?_ f hf
  intro g hg
  obtain ⟨u, hu, -, hτ⟩ := hpiF.2 g hg.2
  intro d
  rw [hτ, MvPowerSeries.coeff_C_mul, mul_comm]
  exact mul_mem_spanIn (hu d) (subset_spanIn hg)

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BlowupChainLifting
