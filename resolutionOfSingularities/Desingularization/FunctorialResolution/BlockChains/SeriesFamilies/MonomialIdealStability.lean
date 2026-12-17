import Desingularization.SemistableReduction.SeriesFamilies.MonomialIdealStability
import Desingularization.FunctorialResolution.BlockChains.GlobalPresentations.StableRefinement
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.BlowupLifts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u

variable (k : Type u) [Field k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BlowupLifts.monomialIdealStrictlyStable (hChF : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hModel : NormalizedBlowupModelProperties k) (hVar : NormalVarietyProperties k) (hKeep : CoeffPreservationProperties k) :
    _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.MonomialIdealStrictlyStable k := by
  intro K _ _ j F W c V J _ hW hVW hmono m hm R hR p hp f hf
  have hRW : R ∈ W := hVW.1 hR
  have hWv := hModel.var hW
  have hWW : Desingularization.LogRegularModels.IsOpenSubspace W W := isOpenIn_self hVar hWv.1
  have hmem : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.IsMember c R p := Or.inr ⟨m, hm, hp⟩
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

end Desingularization.SemistableReduction.BallFamilies.BlowupLifts
