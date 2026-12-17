import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.TiltIdealsWithPrescribedNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

universe u

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TiltSncPrincipalIffOfMoveRefinement Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TiltSupremumLiftsOfMoveRefinement in
theorem tiltSupremumLiftsOfMoveRefinement_of_existsTiltIdealNormEqSupPow (hVB : ExistsTiltIdealNormEqSupPow.{u}) (hBY : ExistsPullbackIdealNormEq.{u}) : TiltSupremumLiftsOfMoveRefinement.{u} := by
  intro p _ O _ _ _ Vp Λ kb _ _ _ _ _ red m t KV _ _ _ j F eqv V Tv r₀ om omD hstd yy J₁ hI hInv hC
  obtain ⟨Jb, D, hD, hbI, hbInv, hbC, hVB'⟩ :=
    hVB p O Vp Λ kb red t KV F eqv V Tv r₀ om omD hstd yy J₁ hI hInv hC
  obtain ⟨JG, hGI, hGInv, hGC, hBY'⟩ :=
    hBY p O Vp Λ kb red t KV F eqv V Tv r₀ om omD hstd yy Jb hbI hbInv hbC
  refine ⟨JG, D, hD, hGI, hGInv, hGC, ?_⟩
  rintro ζ P ⟨hζ, hP, z, hz, hl⟩
  obtain ⟨P', τ, h1, h2, h3⟩ := (yy.lies_eq z ⟨P, hP⟩).1 hl
  rw [hBY' z ζ τ hζ hz h2]
  exact hVB' P P' τ hP h1 h3

theorem tiltSupremumLifts_of_tiltSupremumLiftsOfMoveRefinement (h : TiltSupremumLiftsOfMoveRefinement.{u}) : TiltSupremumLifts.{u} := by
  intro p _ O _ _ _ Vp Λ kb _ _ _ _ _ red m t KV _ _ _ j F eqv V Tv r₀ om hstd yy
  exact h p O Vp Λ kb red t KV F eqv V Tv r₀ om om hstd yy

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
