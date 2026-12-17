import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SncBlowups.IdealNormOnTube
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableSncModel
universe u

theorem existsStableSncModel_of_existsLogResolutionGoodLocus {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (H : Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.Hypotheses k) (hS : PrincipalizationCalculus k)
    (hLS : ExistsBlowupPrincipalizesGoodLocus k) (hLR : ExistsLogResolutionGoodLocus k) (hMonomialIdeal : MonomialIdealProperties k) (hIntegralClosureEqOfNormEq : BallPresentations.IntegralClosureEqOfNormEq k) (hI : BirationalAlgebra.CoherentIdealProperties k) (hPt : BirationalAlgebra.SeminormPointProperties k)
    (hM : BirationalAlgebra.NormalizedBlowupModelProperties k) : ExistsStableSncModel k := by
  intro B J σ hE hJ hσ hg
  obtain ⟨I, hIst, hsee, heq⟩ := exists_isStable_modelBoundsTaylorNorm H hS hPt hI B J σ hE hJ hσ hg
  obtain ⟨I₁, a, hI₁, ha, hov, hsnc, hw⟩ := exists_isStable_liesOver_normalizedBlowup H hS hLS hLR B J I hJ hIst hsee
  refine ⟨a, ha, ?_, ?_⟩
  · exact isRegularWithNormalCrossings_and_isPrincipalAt_pullback H hI hPt hM hMonomialIdeal B J I₁ a hJ hI₁ ha hov hsnc
      (fun w h => ⟨(hw w h).2.1, (hw w h).2.2.1⟩)
  · exact isMonomialIdeal_integralClosure_of_subset H hS hPt hI hMonomialIdeal hIntegralClosureEqOfNormEq B J σ I I₁ a hσ hg hIst hI₁ ha heq
      (fun w h => ⟨(hw w h).2.2.2.1, (hw w h).2.2.2.2⟩)

end Desingularization.SemistableReduction.SingularLocusIdeals
