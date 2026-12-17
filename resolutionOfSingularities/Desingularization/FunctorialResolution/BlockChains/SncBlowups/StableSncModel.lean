import Desingularization.SemistableReduction.SncBlowups.StableSncModel
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.IdealNormOnTube
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableSncModel
universe u

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.existsStableSncModel_of_existsLogResolutionGoodLocus {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (H : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.Hypotheses k) (hS : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.PrincipalizationCalculus k)
    (hLS : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsBlowupPrincipalizesGoodLocus k) (hLR : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsLogResolutionGoodLocus k) (hMonomialIdeal : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.MonomialIdealProperties k) (hIntegralClosureEqOfNormEq : BallPresentations.IntegralClosureEqOfNormEq k) (hI : BirationalAlgebra.CoherentIdealProperties k) (hPt : BirationalAlgebra.SeminormPointProperties k)
    (hM : BirationalAlgebra.NormalizedBlowupModelProperties k) : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSncModel k := by
  intro B J σ hE hJ hσ hg
  obtain ⟨I, hIst, hsee, heq⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSncModel.exists_isStable_modelBoundsTaylorNorm H hS hPt hI B J σ hE hJ hσ hg
  obtain ⟨I₁, a, hI₁, ha, hov, hsnc, hw⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSncModel.exists_isStable_liesOver_normalizedBlowup H hS hLS hLR B J I hJ hIst hsee
  refine ⟨a, ha, ?_, ?_⟩
  · exact _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSncModel.isRegularWithNormalCrossings_and_isPrincipalAt_pullback H hI hPt hM hMonomialIdeal B J I₁ a hJ hI₁ ha hov hsnc
      (fun w h => ⟨(hw w h).2.1, (hw w h).2.2.1⟩)
  · exact _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSncModel.isMonomialIdeal_integralClosure_of_subset H hS hPt hI hMonomialIdeal hIntegralClosureEqOfNormEq B J σ I I₁ a hσ hg hIst hI₁ ha heq
      (fun w h => ⟨(hw w h).2.2.2.1, (hw w h).2.2.2.2⟩)

end Desingularization.SemistableReduction.SingularLocusIdeals
