import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.EtaleCoordinates.EtaleCoordinateCodimensionCriterion
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.ResolutionDescent.AffineResolutionRule
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.ResolutionDescent.AffineSpaceOrigin
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.ResolutionDescent.IndependenceOfEmbedding
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.ResolutionDescent.ClosedEmbeddingIntoAffineSpace
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.FunctorialPrincipalization
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.StrongResolution.EmbeddedBlowupSequence
universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace Desingularization.LogResolution.CharZeroEmbeddedResolution

theorem locallyConstCodimImpliesConstantCodim : LocallyConstCodimImpliesConstantCodim.{u} := by
  intro k _ X X' q _ τ _ c h
  exact hasEtaleCoordCodim_of_locally_smooth_over_affineSpace q τ c h

theorem linearEmbeddingsHaveLocallyConstCodim_of_affineSpaceIsSmooth (hsm : AffineSpaceIsSmooth.{u}) :
    LinearEmbeddingsHaveLocallyConstCodim.{u} := by
  intro k _ n m
  exact ⟨hasSmoothCoordCodim_affineSpaceInl hsm k n m, hasSmoothCoordCodim_affineSpaceInrEmbedding hsm k n m⟩

theorem isIndependentOfPresentedEmbedding_embeddedResolutionRule (Alg : PrincipalizationAlgorithm.{u})
    (hAlg : IsFunctorialPrincipalization Alg) (hw : TransitionsAreBlowupsForEmbeddings Alg) (hsm : AffineSpaceIsSmooth.{u})
    (hcmp : ClosedEmbeddingsRelatedByAutomorphism.{u}) :
    (embeddedResolutionRuleOfPrincipalization Alg hw).IsIndependentOfPresentedEmbedding :=
  isIndependentOfPresentedEmbedding_of_locallyConstCodim Alg hAlg hw hsm hcmp
    locallyConstCodimImpliesConstantCodim (linearEmbeddingsHaveLocallyConstCodim_of_affineSpaceIsSmooth hsm)

end Desingularization.LogResolution.CharZeroEmbeddedResolution

end
