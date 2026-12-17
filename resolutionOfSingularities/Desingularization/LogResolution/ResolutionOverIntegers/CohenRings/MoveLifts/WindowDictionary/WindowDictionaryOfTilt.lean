import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.RefinedTiltPrincipalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.UntiltCenterHypotheses
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
universe u
section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {κ : Type u} [Field κ] [CharP κ p] [Desingularization.LogResolution.FFiniteCharPos κ] {red : Λ →+* κ}
  {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
  {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K] {j : ℕ} {F : EquivariantBoundaryVariety Λ K j} {eqv : PointSpace Λ K → Prop}
  {V : PointSpace Λ K} {T : IdealSheaf Λ K} {r₀ : ℕ} {om : UntiltPointRel Vp Λ K t}

theorem windowPremises_of_tiltStandingHypotheses (hS : TiltStandingHypotheses Vp red F eqv V T r₀ om om) : WindowPremises κ t Vp F :=
  ⟨hS.2.2.2.1, hS.2.1, hS.2.2.2.2.1, hS.2.2.1.1, hS.2.2.1.2, hS.2.2.2.2.2.1, hS.2.2.2.2.2.2.1⟩

theorem nonempty_windowDictionaryData_of_tiltFrame (hB : FrobeniusLiftBase Λ p κ red s t φ) (hS : TiltStandingHypotheses Vp red F eqv V T r₀ om om)
    (yy : TiltFrame Vp Λ κ red F V T r₀ om)
    (hMono : ∀ aa, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsInvertibleMonomialIdeal F V aa → ∃ aa' : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf κ yy.A.K, yy.A.IsStable aa' ∧
      IsMatchedWithExponent yy.A (SeminormPointLiesOver yy) V aa aa' 1 ∧ ∀ R ∈ yy.A.space, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsPrincipalAt (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.pullback yy.A.space aa') R)
    (hPts : TiltSeminormPointsCover.{u}) (hFl : TiltStableIdealLifts.{u}) (hDown : TiltStableIdealDescends.{u}) (hLift : TiltSupremumLifts.{u})
    (hGs : TiltGaussPointNormLe.{u}) (hSnc : TiltSncPrincipalIff.{u}) (hBall : TiltConstOnBallIffDominated.{u})
    (hSupEqIdealNorm : HasSupremumEqIdealNormOnMoveClosedSet Λ p κ red s t φ) (hSG : HasUntiltIdealNormLeSupremum Λ p κ red s t φ) (hCen : HasUntiltCenterOfBlowupPoint Λ p κ red s t φ) (hOff : BlowupOffBoundaryIsSncPrincipal Λ) :
    Nonempty (PowerMatchedWindowDictionaryData κ F om V T) := by
  have hV := windowPremises_of_tiltStandingHypotheses hS
  have hW := hS.2.2.2.2.2.2.2.1
  obtain ⟨hP1, hP2, hP3⟩ := hPts p O Vp Λ κ red t K F eqv V T r₀ om hS yy
  refine ⟨⟨Unit, fun _ => yy.A, fun _ => SeminormPointLiesOver yy, ?_⟩⟩
  exact
    { fin := inferInstance
      exOver := fun P hP => by
        obtain ⟨ζ, h⟩ := hP1 P hP
        exact ⟨(), ζ, h⟩
      under := fun _ ζ P h => hP2 ζ P h
      snc := fun _ => hP3
      fl := fun J hJ => by
        obtain ⟨J', D, h1, h2⟩ := hFl p O Vp Λ κ red t K F eqv V T r₀ om hS yy J hJ
        exact ⟨fun _ => J', D, fun _ => ⟨h1, h2⟩⟩
      flMono := fun aa haa => by
        obtain ⟨aa', h1, h2, h3⟩ := hMono aa haa
        exact ⟨fun _ => aa', fun _ => ⟨h1, h2, h3⟩⟩
      down := fun J' hJ' => by
        obtain ⟨J, D, hD, hT, h⟩ := hDown p O Vp Λ κ red t K F eqv V T r₀ om hS yy (J' ()) (hJ' ())
        exact ⟨J, D, hD, hT, fun _ => h⟩
      lift := fun J₁ h1 h2 h3 => by
        obtain ⟨JG, D, hD, h⟩ := hLift p O Vp Λ κ red t K F eqv V T r₀ om hS yy J₁ h1 h2 h3
        exact ⟨fun _ => JG, D, hD, fun _ => h⟩
      gaussLe := fun _ => hGs p O Vp Λ κ red t K F eqv V T r₀ om hS yy
      supEqIdealNormOnMoveClosedSet := fun J₁ h1 h2 h3 => hSupEqIdealNorm hB K Vp F om eqv V T r₀ hV hW J₁ h1 h2 h3
      supGe := fun J₁ h1 h2 => hSG hB K Vp F eqv V T r₀ hV hW J₁ h1 h2
      sncIff := fun _ => hSnc p O Vp Λ κ red t K F eqv V T r₀ om hS yy
      ballIff := fun _ => (hBall p O Vp Λ κ red t K F eqv V T r₀ om hS yy).1
      ballV := fun _ => (hBall p O Vp Λ κ red t K F eqv V T r₀ om hS yy).2
      cen := hCen hB K Vp F eqv V T r₀ hV hW
      offZ := hOff K p F eqv V T r₀ hW }

theorem nonempty_windowDictionaryData_of_monomialPullback (hB : FrobeniusLiftBase Λ p κ red s t φ) (hS : TiltStandingHypotheses Vp red F eqv V T r₀ om om)
    (yy2 : TiltFrameWithMonomialPullback Vp Λ κ red F V T r₀ om)
    (hPts : TiltSeminormPointsCover.{u}) (hFl : TiltStableIdealLifts.{u}) (hMono : TiltMonomialIdealLiftsPrincipalOfRefinedTilt.{u}) (hDown : TiltStableIdealDescends.{u}) (hLift : TiltSupremumLifts.{u})
    (hGs : TiltGaussPointNormLe.{u}) (hSnc : TiltSncPrincipalIff.{u}) (hBall : TiltConstOnBallIffDominated.{u})
    (hSupEqIdealNorm : HasSupremumEqIdealNormOnMoveClosedSet Λ p κ red s t φ) (hSG : HasUntiltIdealNormLeSupremum Λ p κ red s t φ) (hCen : HasUntiltCenterOfBlowupPoint Λ p κ red s t φ) (hOff : BlowupOffBoundaryIsSncPrincipal Λ) :
    Nonempty (PowerMatchedWindowDictionaryData κ F om V T) :=
  nonempty_windowDictionaryData_of_tiltFrame hB hS yy2.toTiltFrame (hMono p O Vp Λ κ red t K F eqv V T r₀ om hS yy2)
    hPts hFl hDown hLift hGs hSnc hBall hSupEqIdealNorm hSG hCen hOff
end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
