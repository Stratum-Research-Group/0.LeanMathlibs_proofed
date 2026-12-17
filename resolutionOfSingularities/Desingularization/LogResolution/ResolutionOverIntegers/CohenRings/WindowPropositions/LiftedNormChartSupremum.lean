import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.WindowPropositions.RadiusBoundNormTransfer
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.WindowPropositions.TiltFrameExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.WindowPropositions.NaturalCoverOpenMoves
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.GradedChartCover.GradedLocalExpansionData
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] [Desingularization.LogResolution.FrobeniusFinite κ]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def ExistsTiltWithProductStructureOfAlgClosed : Prop := ∀ [IsNoetherianRing Λ] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (red : Λ →+* κ) {e mt : ℕ} (s : Fin e → Λ) (t : Fin mt → Λ) (φ : Λ →+* Λ) (hB : FrobeniusLiftBase Λ p κ red s t φ),
  MonicPolynomialsHaveRoots Vp → ExistsTiltWithProductStructure Vp Λ hB

theorem existsTiltFrame_of_frobeniusLiftBase (hB : FrobeniusLiftBase Λ p κ red s t φ) (H : LiftedNormChartSupremumHypotheses.{u}) (hT : ExistsTiltWithProductStructureOfAlgClosed Λ p κ) :
    letI : Desingularization.LogResolution.FFiniteCharPos κ := Desingularization.LogResolution.FFiniteCharPos.of_charP_of_frobeniusFinite κ p
    ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O), ExistsTiltFrameWithMonomialPullbackTrivialMoves Vp Λ κ :=
  letI : Desingularization.LogResolution.FFiniteCharPos κ := Desingularization.LogResolution.FFiniteCharPos.of_charP_of_frobeniusFinite κ p
  haveI := hB.isNoetherianRing_of_frobeniusLiftBase
  fun O _ _ _ Vp red' _ t' _ _ _ _ _ F V Tv r₀ h1 h2 =>
    existsTiltFrameTrivialMoves_of_tiltWithProductStructure Vp Λ κ hB H.flatPAdicLiftExists (H.hom Λ) (fun r _ _ a b c h => hT O Vp r a b c h h2.2.2.2.2.2.2) red' t' F V Tv r₀ h1 h2

theorem torusWindowProposition_of_liftedNormChartSupremum (H : LiftedNormChartSupremumHypotheses.{u}) (hT : ExistsTiltWithProductStructureOfAlgClosed Λ p κ) :
    ResolutionHypothesesOfCharP p κ → TorusWindowPropositionWithoutLevelIdeals Λ p κ red s t φ := fun hR hB =>
  letI : Desingularization.LogResolution.FFiniteCharPos κ := Desingularization.LogResolution.FFiniteCharPos.of_charP_of_frobeniusFinite κ p
  haveI := hB.isNoetherianRing_of_frobeniusLiftBase
  H.chartExtensionTiltNormHypotheses.torusWindowProposition Λ p κ red s t φ (existsTiltFrame_of_frobeniusLiftBase Λ p κ red s t φ hB H hT) hR hB

theorem windowProposition_of_liftedNormChartSupremum (H : LiftedNormChartSupremumHypotheses.{u}) (hT : ExistsTiltWithProductStructureOfAlgClosed Λ p κ)
    (hWC : letI : Desingularization.LogResolution.FFiniteCharPos κ := Desingularization.LogResolution.FFiniteCharPos.of_charP_of_frobeniusFinite κ p
      ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O), NaturalCoverAndOpenMoveCharacterization Vp Λ κ)
    (hNat : MixedChartAdditivity.GradedChartHypotheses.NaturalChartsCoverOfStandardHyp Λ p κ red s t φ) : ResolutionHypothesesOfCharP p κ → WindowPropositionWithoutLevelIdeals Λ p κ red s t φ := fun hR hB =>
  letI : Desingularization.LogResolution.FFiniteCharPos κ := Desingularization.LogResolution.FFiniteCharPos.of_charP_of_frobeniusFinite κ p
  haveI := hB.isNoetherianRing_of_frobeniusLiftBase
  H.chartExtensionTiltNormHypotheses.windowProposition Λ p κ red s t φ (existsTiltFrame_of_frobeniusLiftBase Λ p κ red s t φ hB H hT)
    (fun O _ _ _ Vp red' _ t' _ _ _ _ _ _ _ _ _ _ F₀ _ X' V Tv r₀ N h1 h2 h3 h4 hAC =>
      existsTiltFrameOverBase_of_naturalCoverAndOpenMoves Vp Λ κ H.flatPAdicLiftExists (H.hom Λ) (fun r _ _ a b c h => hT O Vp r a b c h hAC) (hWC O Vp)
        red' t' F₀ X' V Tv r₀ N h1 h2 h3 h4 hAC) (supTConstAlongOpenMoves_of_gradedLocalExpansion Λ κ (MixedChartAdditivity.GradedChartHypotheses.gradedLocalExpansionDataExists_of_naturalChartsCover Λ p κ red s t φ hNat)) hR hB
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction
