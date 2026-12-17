import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.BoundaryPSpanning
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.InvariantTransfer
open scoped NNReal IntermediateField
open Polynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable {p : ℕ} [Fact p.Prime]

theorem boundaryPSpanningStable_isRecentreStepFull (hHat : CompletionPBasisOfPBasisOfAdicFiner.{u} p) (hRefinementLocal : RefinementRingLocalWithPBasis.{u} p) (hF : SeparableRootMemFrobeniusClosure.{u} p)
    (hSI : CenterRingIsLocalNoetherianAdicWithPBasis.{u} p) :
    BoundaryPSpanningStableUnderStepKind.{u} p (@fun _ _ _ w _ _ _ _ _ _ σ σ' rc => IsRecentreStepFull p w σ σ' rc) := by
  intro Ω _ _ _ w hc κ₀ K₀ n r₀ d₀ ψ _ _ σ σ' rc N τ hrel hinv
  have hrel' : IsRecentreStepFull p w σ σ' rc := hrel
  obtain ⟨_hk, href, hκ, hcoef, _hlam, hfc, hdf, _hroots, _hdist, _hl, hU', hSp, hcR, hDen, hmSp, _hmy, _hmc,
    _hmD, hmdf⟩ := hrel'
  have hplus := isPPowerInvariant_refinedCenterRing_of_refinesMonomially hHat hRefinementLocal w hc σ rc.Sp τ href hinv.1 hinv.2
  have h3 : σ.U - σ'.U ∈ σ'.ch.ambientSubring := by
    rw [hU', sub_sub_cancel]
    exact hcR
  have hres := isPPowerInvariant_of_adjoin_separableRoot hHat hF hSI w hc σ σ' rc.Sp rc.c rc.f τ hκ h3 hSp hcR hDen hmSp hcoef hfc hdf hmdf
    hplus.1 hplus.2
  exact ⟨hres.1, hres.2⟩

theorem boundaryPSpanningStable_isAdjoinRootStep (hHat : CompletionPBasisOfPBasisOfAdicFiner.{u} p) (hRefinementLocal : RefinementRingLocalWithPBasis.{u} p) (hF : SeparableRootMemFrobeniusClosure.{u} p)
    (hSI : CenterRingIsLocalNoetherianAdicWithPBasis.{u} p) :
    BoundaryPSpanningStableUnderStepKind.{u} p (@fun _ _ _ w _ _ _ _ _ _ σ σ' rc => IsAdjoinRootStep p w σ σ' rc) := by
  intro Ω _ _ _ w hc κ₀ K₀ n r₀ d₀ ψ _ _ σ σ' rc N τ hrel hinv
  have hrel' : IsAdjoinRootStep p w σ σ' rc := hrel
  obtain ⟨_hk, href, hκ, _hj, _han, _hdist, hcoef, _hlam, hfa, hdf, _hroots, _hl, hU', hSp, haR, hDen, hmSp, _hmy,
    _hma, _hmD, hmdf⟩ := hrel'
  have hplus := isPPowerInvariant_refinedCenterRing_of_refinesMonomially hHat hRefinementLocal w hc σ rc.Sp τ href hinv.1 hinv.2
  have h3 : σ.U - σ'.U ∈ σ'.ch.ambientSubring := by
    rw [hU', sub_self]
    exact Subring.zero_mem _
  have hres := isPPowerInvariant_of_adjoin_separableRoot hHat hF hSI w hc σ σ' rc.Sp rc.a rc.f τ hκ h3 hSp haR hDen hmSp hcoef hfa hdf hmdf
    hplus.1 hplus.2
  exact ⟨hres.1, hres.2⟩

theorem boundaryPSpanningStable_isExchangeStepFull (hHat : CompletionPBasisOfPBasisOfAdicFiner.{u} p) (hRefinementLocal : RefinementRingLocalWithPBasis.{u} p) (hSI : CenterRingIsLocalNoetherianAdicWithPBasis.{u} p)
    (hM1 : MonomialsTransferAlongStep.{u} p) (hJ : GeneratorsMemJacobianSet.{u} p) :
    BoundaryPSpanningStableUnderStepKind.{u} p (@fun _ _ _ w _ _ _ _ _ _ σ σ' rc => IsExchangeStepFull p w σ σ' rc) := by
  intro Ω _ _ _ w hc κ₀ K₀ n r₀ d₀ ψ hψ hE σ σ' rc N τ hrel hinv
  have hres := invariantPowerFormTransferOfRelated_of_jacobian hHat hRefinementLocal hSI hM1 hJ Ω w hc κ₀ K₀ n r₀ d₀ ψ hψ hE σ σ' rc N τ hrel hinv.1 hinv.2
  exact ⟨hres.1, hres.2⟩

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
