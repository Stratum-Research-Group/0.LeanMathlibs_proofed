import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.TiltLiftingAndDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.WindowPropositions.UnitIdealNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
universe u
namespace TiltIdealCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TiltSncPrincipalIffOfMoveRefinement
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltFrameReduction.IdealNormDomination

theorem existsHomogeneousIdealOfStableAt_of_tiltIdeal (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] (hB : ExistsTiltIdealOfStable p Λ kb) (hQ : ExistsBaseIdealOfTiltIdeal p Λ kb) :
    ExistsHomogeneousIdealOfStableAt p Λ kb := by
  intro O _ _ _ Vp red m t KV _ _ _ j F eqv V Tv r₀ om hstd yy J' hJ'
  obtain ⟨Ib, e, he, hIs, hInv, hCo, hnm, hball, hfib⟩ := hB O Vp red t KV F eqv V Tv r₀ om hstd yy J' hJ'
  obtain ⟨I, D, hD, hIsI, hInvI, hCoI, hval⟩ :=
    hQ O Vp red t KV F eqv V Tv r₀ om hstd yy Ib hIs hInv hCo hball hfib
  refine ⟨I, e * D, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), hIsI, hInvI, hCoI, ?_⟩
  intro ζ P h
  obtain ⟨z, P', τ, wb, hζ, hP, hz, h1, h2, h3, hwb⟩ := exists_chain_of_lies yy h
  rw [hval P P' τ wb hP h1 h3 hwb, ← hnm ζ z τ wb hζ hz h2 hwb, pow_mul]

theorem existsTorusStableIdealOfStable_of_stableNormConst (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] (hN : ExistsHomogeneousIdealOfStableAt p Λ kb) (hC : StableNormConstAlongMovesAt p Λ kb) :
    ExistsTorusStableIdealOfStable p Λ kb := by
  intro O _ _ _ Vp red m t KV _ _ _ j F eqv V Tv r₀ om hstd yy J' hJ'
  obtain ⟨J, D, hD, hI, hInv, hCo, hm⟩ := hN O Vp red t KV F eqv V Tv r₀ om hstd yy J' hJ'
  classical
  have hw : ∀ z : TubeTiltPoint Vp yy.A, ∃ w : yy.A.Point, w ∈ yy.A.F.tube yy.A.space ∧ LiesOverSeminormPoint z.1 w := by
    intro z
    obtain ⟨w, hw, hzw⟩ := z.2
    obtain ⟨h1, h2, R, hR, hc⟩ := hw
    exact ⟨w, ⟨h1, h2, R, hR.1, hc⟩, hzw⟩
  let g : TubeTiltPoint Vp yy.A → ℝ := fun z => yy.A.idealNorm J' (Classical.choose (hw z))
  have hg : ∀ z z', (yy.dict.omY z z' ∨ yy.dict.torY z z') → g z' = g z := fun z z' hzz =>
    hC O Vp red t KV F eqv V Tv r₀ om hstd yy J' hJ' z z'
      _ _ hzz (Classical.choose_spec (hw z)).2 (Classical.choose_spec (hw z')).2
  have hval : ∀ (P : UntiltPoint Vp Λ KV t) (hP : P ∈ boundaryPoints (Vp := Vp) (t := t) F V) (z : TubeTiltPoint Vp yy.A), yy.dict.lies z ⟨P, hP⟩ →
      untiltIdealNorm V J P = g z ^ D := by
    intro P hP z hz
    exact hm _ P ⟨(Classical.choose_spec (hw z)).1, hP, z, (Classical.choose_spec (hw z)).2, hz⟩
  refine ⟨J, D, hD, ⟨hI, hInv, hCo, ?_⟩, hm⟩
  intro P hP Q ⟨hmv, hQ⟩
  have hch : ∃ z z', yy.dict.lies z ⟨P, hP⟩ ∧ yy.dict.lies z' ⟨Q, hQ⟩ ∧
      Relation.ReflTransGen (fun y y' => yy.dict.omY y y' ∨ yy.dict.torY y y') z z' := by
    rcases hmv with ho | hb
    · exact yy.dict.conv_om _ _ ((yy.om_eq ⟨P, hP⟩ ⟨Q, hQ⟩).2 ho)
    · obtain ⟨z, z', h1, h2, h3⟩ := yy.dict.conv_ball _ _ ((yy.tball_eq ⟨P, hP⟩ ⟨Q, hQ⟩).2 hb)
      exact ⟨z, z', h1, h2, Relation.ReflTransGen.single (Or.inl h3)⟩
  obtain ⟨z, z', hz, hz', hzz⟩ := hch
  rw [hval Q hQ z' hz', hval P hP z hz, eq_of_reflTransGen _ g hg hzz]

end TiltIdealCorrespondence
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
