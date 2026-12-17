import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.TiltConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SupremumConditionsForAllBases
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

universe u

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas in
theorem tiltStableIdealLifts_of_tiltSupremumLifts (hLift : TiltSupremumLifts.{u}) (hGL : TiltGaussPointNormLe.{u})
    (hWindowForAllBases : WindowForAllBases.{u}) : TiltStableIdealLifts.{u} := by
  intro p _ O _ _ _ Vp Λ kb _ _ _ _ _ red m t KV _ _ _ j F eqv V Tv r₀ om hstd yy J hJ
  obtain ⟨⟨e, s, φ, hB⟩, h2, h3, h4, h5, h6, hAC, hwin, -, -, -⟩ := id hstd
  have hP := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.RelativeResolutionHypotheses.stableIdealAndLocalization kb
  have hw33 := hWindowForAllBases Λ p kb red s t φ hB KV Vp F om eqv V Tv r₀ ⟨h4, h2, h5, h3.1, h3.2, h6, hAC⟩ hwin J hJ.1 hJ.2.1 hJ.2.2.1 (boundaryPoints (Vp := Vp) (t := t) F V)
    subset_rfl (fun P hP Q hQ hm => ⟨hQ, hJ.2.2.2 P hP Q hm⟩)
  obtain ⟨JG, D, hD, hI, hInv, hCo, hJG⟩ :=
    hLift p O Vp Λ kb red t KV F eqv V Tv r₀ om hstd yy J hJ.1 hJ.2.1 hJ.2.2.1
  have hval : ∀ ζ P, SeminormPointLiesOver yy ζ P → yy.A.idealNorm JG ζ = untiltIdealNorm V J P ^ D := fun ζ P hl => by
    obtain ⟨-, hPZ, -⟩ := id hl
    rw [hJG ζ P hl, hw33 P hPZ]
  obtain ⟨Jst, hSt, hsub, hgauss⟩ := (hP.2.2.1 yy.A.K yy.A.j yy.A.F yy.A.space yy.A.space yy.A.c
    (hP.2.2.2.2.2.2.2.2.sm _ _ _) (IdealNormMonotonicity.isOpenIn_self_of_isNormalSeparatedVariety yy.A.F.var) yy.A.F.inv).2.2.1 JG hI hCo
  have hmono : ∀ ζ, yy.A.idealNorm JG ζ ≤ yy.A.idealNorm Jst ζ := fun ζ =>
    IdealNormMonotonicity.idealNorm_mono (IdealNormMonotonicity.isOpenIn_self_of_isNormalSeparatedVariety yy.A.F.var) hSt.1.1 hsub ζ
  refine ⟨Jst, D, hSt, hD, fun ζ P hl => ?_⟩
  obtain ⟨-, hPZ, -⟩ := id hl
  obtain ⟨η, hη, hle⟩ := hGL p O Vp Λ kb red t KV F eqv V Tv r₀ om hstd yy JG hI hInv hCo
    (boundaryPoints (Vp := Vp) (t := t) F V) (fun P => untiltIdealNorm V J P ^ D) subset_rfl
    (fun P hP Q hQ hm => ⟨hQ, by simp only [hJ.2.2.2 P hP Q hm]⟩)
    (fun ζ P _ hl => hval ζ P hl) ζ P hPZ hl
  have hg := hgauss ζ hl.1 η hη
  have heq : yy.A.idealNorm Jst ζ = yy.A.idealNorm JG ζ := le_antisymm (by
    show Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.idealNorm yy.A.space Jst ζ ≤ _
    rw [hg]; exact hle) (hmono ζ)
  rw [heq, hval ζ P hl]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
