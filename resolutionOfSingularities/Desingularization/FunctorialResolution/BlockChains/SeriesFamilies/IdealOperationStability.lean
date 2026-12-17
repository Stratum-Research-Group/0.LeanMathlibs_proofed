import Desingularization.SemistableReduction.SeriesFamilies.IdealOperationStability
import Desingularization.FunctorialResolution.BlockChains.GlobalPresentations.StableRefinement
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.BlowupLifts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u

section
open scoped Pointwise
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

end

variable (k : Type u) [Field k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BlowupLifts.isStableUnderIdealOps (hChF : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hModel : NormalizedBlowupModelProperties k) (hVar : NormalVarietyProperties k) (hKeep : CoeffPreservationProperties k) (hIcl : IntegralClosureProperties k) (hCoherentIdealProperties : CoherentIdealProperties k) :
    _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.IsStableUnderIdealOps k := by
  intro K _ _ j F c
  have hX := hModel.self F
  have hXX := isOpenIn_self hVar F.var
  have hkeep : ∀ R ∈ F.X, ∀ m ∈ c.M, ∀ p ∈ m.presentationsAt R, PreservesCoeffs p.τ R := fun R hR m hm p hp =>
    (hChF.mapsCoeffsInto_of_isMember c F.var F.inv hR (Or.inr ⟨m, hm, hp⟩)).1
  refine ⟨⟨hX.2, fun m hm R hR p hp f hf => ?_⟩, fun I J hI hJ => ?_⟩
  · have h1 := c.πst m hm R hR p hp
    rw [hCoherentIdealProperties.pull_self F.var F.idl hR] at h1
    exact h1 f hf
  have hq := hModel.qops hX.1 hXX hI.1 hJ.1
  have hCoeffsI : ∀ m ∈ c.M, ∀ R ∈ F.X, ∀ p ∈ m.presentationsAt R, CoeffsInIntegralClosure R p.τ (Submodule.span R (I R)) :=
    fun m hm R hR p hp => coeffsInIntegralClosure_span hIcl hKeep (hkeep R hR m hm p hp) (hI.2 m hm R hR p hp)
  have hPJ : ∀ m ∈ c.M, ∀ R ∈ F.X, ∀ p ∈ m.presentationsAt R, CoeffsInIntegralClosure R p.τ (Submodule.span R (J R)) :=
    fun m hm R hR p hp => coeffsInIntegralClosure_span hIcl hKeep (hkeep R hR m hm p hp) (hJ.2 m hm R hR p hp)
  refine ⟨⟨hq.2.1, fun m hm R hR p hp f hf => ?_⟩, ⟨hq.1, fun m hm R hR p hp f hf => ?_⟩,
    fun n => ⟨hq.2.2.1 n, fun m hm R hR p hp f hf => ?_⟩⟩
  · refine coeffsInIntegralClosure_span hIcl hKeep (hkeep R hR m hm p hp) ?_ f hf
    have hsub : ∀ S : Set K, S ⊆ I R ∪ J R → Desingularization.LogRegularModels.integralClosureIdeal R S ⊆ Desingularization.LogRegularModels.integralClosureIdeal R (I R ∪ J R) := fun S hS =>
      hIcl.mono le_rfl (fun x hx => hIcl.span.2.2.1 (Submodule.subset_span (hS hx)))
    rintro g (hg | hg) d
    · exact hsub _ Set.subset_union_left (hI.2 m hm R hR p hp g hg d)
    · exact hsub _ Set.subset_union_right (hJ.2 m hm R hR p hp g hg d)
  · rw [mulIdeal_eq] at hf ⊢
    exact coeffsInIntegralClosure_mul hIcl hKeep (hkeep R hR m hm p hp) (hCoeffsI m hm R hR p hp) (hPJ m hm R hR p hp) f hf
  · exact coeffsInIntegralClosure_pow hIcl hKeep (hkeep R hR m hm p hp) (hCoeffsI m hm R hR p hp) n f hf

end Desingularization.SemistableReduction.BallFamilies.BlowupLifts
