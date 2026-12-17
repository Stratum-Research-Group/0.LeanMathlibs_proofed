import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.MonomialIntegralClosureIdeal
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SncModelOfResolvable
universe u

theorem sncModelOfResolvable_of_localResolutionHypotheses {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (H : Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.LocalResolutionHypotheses k) (hS : MonomializationCalculus k)
    (hLS : BlowupMonomializesOnLogRegularLocus k) (hLR : LogResolutionOfLogRegularLocus k) (hMonomialIdealProperties : MonomialIdealProperties k) (hIntegralClosureEqOfNormEq : GlobalPresentations.IntegralClosureEqOfNormEq k) (hI : BirationalSubalgebras.IdealSheafProperties k) (hPt : BirationalSubalgebras.ValuativePointProperties k)
    (hM : BirationalSubalgebras.ModelProperties k) : SncModelOfResolvable k := by
  intro B J σ hE hJ hσ hg
  obtain ⟨I, hIst, hsee, heq⟩ := exists_isStable_isDominatedAt_of_isStablePrincipal H hS hPt hI B J σ hE hJ hσ hg
  obtain ⟨I₁, a, hI₁, ha, hov, hsnc, hw⟩ := exists_normalizedBlowup_liesOver_isLogRegularAtCenter H hS hLS hLR B J I hJ hIst hsee
  refine ⟨a, ha, ?_, ?_⟩
  · exact isSimpleNormalCrossingsAt_and_isPrincipalAt_of_liesOver H hI hPt hM hMonomialIdealProperties B J I₁ a hJ hI₁ ha hov hsnc
      (fun w h => ⟨(hw w h).2.1, (hw w h).2.2.1⟩)
  · exact isMonomialIdeal_integralClosureIdeal_of_isStablePrincipal H hS hPt hI hMonomialIdealProperties hIntegralClosureEqOfNormEq B J σ I I₁ a hσ hg hIst hI₁ ha heq
      (fun w h => ⟨(hw w h).2.2.2.1, (hw w h).2.2.2.2⟩)

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
