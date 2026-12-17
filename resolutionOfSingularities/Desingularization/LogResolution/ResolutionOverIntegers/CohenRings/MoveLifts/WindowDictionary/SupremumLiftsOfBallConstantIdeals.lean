import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SupremumLiftsOfTiltIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.UntiltCenterHypotheses
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

universe u

namespace TiltSupremumLiftsOfMoveRefinement

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TiltSncPrincipalIffOfMoveRefinement

def ExistsTiltIdealNormEqPowOfBallConstant : Prop := ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ)
  (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j) (eqv : PointSpace Λ KV → Prop)
  (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om omD : UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om omD → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ omD,
  ∀ J, IsCoherentIdeal V J → F.G.IsHomogeneousIdeal V J → IsCosupportedIn V J (pullback F.X F.π) →
    (∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F V, ∀ Q ∈ boundaryPoints (Vp := Vp) (t := t) F V,
      InBall (p := p) (π := pullback F.X F.π) (U := V) (AlgHom.id Λ KV) P Q (untiltIdealNorm V Tv P).toNNReal false →
      untiltIdealNorm V J Q = untiltIdealNorm V J P) →
    ∃ (Jb : IdealSheaf kb yy.tiltData.Kb) (D : ℕ), 1 ≤ D ∧ IsCoherentIdeal yy.tiltData.T.Fb.X Jb ∧ yy.tiltData.T.Fb.G.IsHomogeneousIdeal yy.tiltData.T.Fb.X Jb ∧
      IsCosupportedIn yy.tiltData.T.Fb.X Jb (pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π) ∧
      ∀ (P : UntiltPoint Vp Λ KV t) (P' : UntiltPoint Vp Λ yy.tiltData.Kh t) (τ : TiltPoint Vp kb yy.tiltData.Kb), P ∈ boundaryPoints (Vp := Vp) (t := t) F V →
        UntiltPointRestriction.IsRestriction yy.tiltData.ι P' P → yy.tiltData.T.toCompletionTiltPair.Corresponds P' τ →
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TiltSncPrincipalIffOfMoveRefinement.idealNorm yy.tiltData.T.Fb.X Jb τ = untiltIdealNorm V J P ^ D

theorem existsTiltIdealNormEqSupPow_of_ballConstant
    (hQ : ∀ (p : ℕ) [Fact p.Prime] (Λ κ : Type u) [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p] (red : Λ →+* κ)
      {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ), HasSupremumPowOfHomogeneousIdealNorm Λ p κ red s t φ)
    (hBall : ∀ (p : ℕ) [Fact p.Prime] (Λ κ : Type u) [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p]
      (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ), HasSupremumConstantOnClosedBall Λ p κ red s t φ)
    (hT : ExistsTiltIdealNormEqPowOfBallConstant.{u}) : ExistsTiltIdealNormEqSupPow.{u} := by
  intro p _ O _ _ _ Vp Λ kb _ _ _ _ _ red m t KV _ _ _ j F eqv V Tv r₀ om omD hstd yy J₁ hI hInv hC
  have hstd' := hstd
  obtain ⟨⟨e, s, φ, hB⟩, hSC, ⟨hCy, hRB⟩, hFp, hF1, hBig, hAC, hWin, hZc, _, _⟩ := hstd'
  have hVP : WindowPremises kb t Vp F := ⟨hFp, hSC, hF1, hCy, hRB, hBig, hAC⟩
  obtain ⟨D₁, J, hD₁, hJI, hJInv, hJC, hJ⟩ :=
    hQ p Λ kb red s t φ hB KV Vp F eqv V Tv r₀ hVP hWin hZc J₁ hI hInv hC
  have hconst : ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F V, ∀ Q ∈ boundaryPoints (Vp := Vp) (t := t) F V,
      InBall (p := p) (π := pullback F.X F.π) (U := V) (AlgHom.id Λ KV) P Q (untiltIdealNorm V Tv P).toNNReal false →
      untiltIdealNorm V J Q = untiltIdealNorm V J P := by
    intro P hP Q hQ' hb
    rw [hJ P hP, hJ Q hQ', hBall p Λ kb red s t φ hB KV Vp F eqv V Tv r₀ hVP hWin J₁ hI hC P hP Q hb]
  obtain ⟨Jb, D₂, hD₂, hbI, hbInv, hbC, hb⟩ :=
    hT p O Vp Λ kb red t KV F eqv V Tv r₀ om omD hstd yy J hJI hJInv hJC hconst
  refine ⟨Jb, D₁ * D₂, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)), hbI, hbInv, hbC, ?_⟩
  intro P P' τ hP h1 h3
  rw [hb P P' τ hP h1 h3, hJ P hP, pow_mul]

theorem tiltSupremumLiftsOfMoveRefinement_of_existsPullbackIdealNormEq
    (hQ : ∀ (p : ℕ) [Fact p.Prime] (Λ κ : Type u) [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p] (red : Λ →+* κ)
      {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ), HasSupremumPowOfHomogeneousIdealNorm Λ p κ red s t φ)
    (hBall : ∀ (p : ℕ) [Fact p.Prime] (Λ κ : Type u) [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p]
      (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ), HasSupremumConstantOnClosedBall Λ p κ red s t φ)
    (hT : ExistsTiltIdealNormEqPowOfBallConstant.{u}) (hBY : ExistsPullbackIdealNormEq.{u}) : TiltSupremumLiftsOfMoveRefinement.{u} :=
  tiltSupremumLiftsOfMoveRefinement_of_existsTiltIdealNormEqSupPow (existsTiltIdealNormEqSupPow_of_ballConstant hQ hBall hT) hBY

theorem tiltSupremumLifts_of_existsPullbackIdealNormEq
    (hQ : ∀ (p : ℕ) [Fact p.Prime] (Λ κ : Type u) [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p] (red : Λ →+* κ)
      {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ), HasSupremumPowOfHomogeneousIdealNorm Λ p κ red s t φ)
    (hBall : ∀ (p : ℕ) [Fact p.Prime] (Λ κ : Type u) [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p]
      (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ), HasSupremumConstantOnClosedBall Λ p κ red s t φ)
    (hT : ExistsTiltIdealNormEqPowOfBallConstant.{u}) (hBY : ExistsPullbackIdealNormEq.{u}) : TiltSupremumLifts.{u} :=
  tiltSupremumLifts_of_tiltSupremumLiftsOfMoveRefinement (tiltSupremumLiftsOfMoveRefinement_of_existsPullbackIdealNormEq hQ hBall hT hBY)

end TiltSupremumLiftsOfMoveRefinement

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
