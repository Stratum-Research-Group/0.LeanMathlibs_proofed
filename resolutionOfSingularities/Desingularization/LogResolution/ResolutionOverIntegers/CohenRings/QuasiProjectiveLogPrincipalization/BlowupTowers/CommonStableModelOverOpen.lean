import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.CommonOpenAgreement
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ShadowPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.RadiusTorsorFrame
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.BaseInvertibleBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.StableIdealOverOpen
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.StableIdealOverOpen end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.StableIdealOverOpen
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.StableIdealOverOpen.IdealSheafMonotonicity end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.StableIdealOverOpen.IdealSheafMonotonicity

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

namespace CommonStableModel
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.StableIdealOverOpen
namespace BoundaryPointsSupremum
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.StableIdealOverOpen Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.StableIdealOverOpen.IdealSheafMonotonicity
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {tb : Fin mt → Λ}

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonStableModel.BoundaryPointsSupremum.boundaryPoints_mono {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) {A B : PointSpace Λ K} (hs : A ⊆ B) {P : UntiltPoint Vp Λ K tb}
    (hP : P ∈ boundaryPoints (Vp := Vp) (t := tb) F A) : P ∈ boundaryPoints (Vp := Vp) (t := tb) F B := by
  obtain ⟨⟨h1, h2, ⟨R, hR, hc⟩, h4⟩, h5⟩ := hP
  exact ⟨⟨h1, h2, ⟨R, hs hR, hc⟩, h4⟩, h5⟩

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonStableModel.BoundaryPointsSupremum.mem_boundaryPoints_of_isCenter {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) {A B : PointSpace Λ K} {P : UntiltPoint Vp Λ K tb} (hP : P ∈ boundaryPoints (Vp := Vp) (t := tb) F B)
    {R : Subalgebra Λ K} (hR : R ∈ A) (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R) : P ∈ boundaryPoints (Vp := Vp) (t := tb) F A :=
  ⟨⟨hP.1.1, hP.1.2.1, ⟨R, hR, hc⟩, hP.1.2.2.2⟩, hP.2⟩

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonStableModel.BoundaryPointsSupremum.untiltIdealNorm_eq_sSup_of_isCenter [FaithfulSMul Λ K] (hPt : ValuativePointProperties Λ) {W A : PointSpace Λ K} (hW : IsNormalVariety W) (hA : A ⊆ W)
    {R₀ : Subalgebra Λ K} (hR₀ : R₀ ∈ A) {P : UntiltPoint Vp Λ K tb} (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R₀) (J : IdealSheaf Λ K) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm A J P = sSup {t | ∃ f ∈ J R₀, t = P.seminorm f} := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm
  congr 1
  ext t
  constructor
  · rintro ⟨R, hR, hcR, f, hf, rfl⟩
    obtain rfl := PointShadow.isCenter_unique hPt hW (hA hR) (hA hR₀) hcR hc
    exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨R₀, hR₀, hc, f, hf, rfl⟩

end BoundaryPointsSupremum

section
variable {Λ K : Type u} [CommRing Λ] [IsLocalRing Λ] [Field K] [Algebra Λ K]
  [FaithfulSMul Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {tb : Fin mt → Λ} {j : ℕ}

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonStableModel.BoundaryPointsSupremum Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.StableIdealOverOpen.IdealSheafMonotonicity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.StableIdealOverOpen.IdealSheafMonotonicity in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonStableModel.existsCommonStableModelOverOpen_of_frobeniusLiftBase {κ : Type u} [Field κ] [CharP κ p] {red : Λ →+* κ} {eb : ℕ} {sb : Fin eb → Λ} {φ : Λ →+* Λ}
    (hBR : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red sb tb φ) (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ) (F : EquivariantBoundaryVariety Λ K j) (om : UntiltPointRel Vp Λ K tb) (eqv : PointSpace Λ K → Prop)
    (hBall : BallAgreesOnCommonOpen Λ p κ red sb tb φ) (hLoc : NormalizedBlowupsAgreeOfNormPowEq Λ p κ red sb tb φ) (hPrin : IsPrincipalAtOfNormPowEq Λ p κ red sb tb φ)
    (hp : F.p = p) (hsc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F tb) : StablePrincipalization.ExistsCommonStableModelOverOpen F om eqv κ := by
  intro hAC _hSF hBE hOC V₀ V₁ O' T I₀ I' J₀ J₁ r₀ D₀ D₁ h0 h1 hW2 hO0 hO1 hOinv _hQ0 _hQ1 hI' hD0 hJ0 hJ0n hsnc
    hD1 hJ1 hJ1n
  have hPt := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativePointProperties Λ hBR
  have hMod := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties Λ hBR hFN
  rcases O'.eq_empty_or_nonempty with hE | hNE
  · subst hE
    refine ⟨J₁, hJ1, ?_, ?_⟩
    · ext R; simp [Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.dominatingPart]
    · intro R hR; simp [Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.dominatingPart] at hR
  obtain ⟨W₀, hW₀, hV₀W⟩ := h0.1
  obtain ⟨W₁, hW₁, hV₁W⟩ := h1.1
  have hv0 : IsNormalVariety W₀ := (hMod.var hW₀).1
  have hv1 : IsNormalVariety W₁ := (hMod.var hW₁).1
  have hQI' : F.IsAdmissibleIdeal O' I' := ⟨isCoherentIdeal_mono hI'.1 hO0.1, gradingInvariantIdeal_mono F.G hI'.2.1 hO0.1, isCosupportedIn_of_subset hI'.2.2.1 hO0.1⟩
  obtain ⟨hQW, hcl⟩ := hMod.closeUp K j F W₁ O' I' hW₁ (isOpenSubspace_trans hO1 hV₁W) hNE hOinv hQI'
  have hat0 : ∀ (P : UntiltPoint Vp Λ K tb) (R : Subalgebra Λ K), R ∈ O' → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R → ∀ J : IdealSheaf Λ K,
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V₀ J P = sSup {t | ∃ f ∈ J R, t = P.seminorm f} :=
    fun P R hR hc J => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonStableModel.BoundaryPointsSupremum.untiltIdealNorm_eq_sSup_of_isCenter hPt hv0 hV₀W.1 (hO0.1 hR) hc J
  have hat1 : ∀ (P : UntiltPoint Vp Λ K tb) (R : Subalgebra Λ K), R ∈ O' → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R → ∀ J : IdealSheaf Λ K,
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V₁ J P = sSup {t | ∃ f ∈ J R, t = P.seminorm f} :=
    fun P R hR hc J => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonStableModel.BoundaryPointsSupremum.untiltIdealNorm_eq_sSup_of_isCenter hPt hv1 hV₁W.1 (hO1.1 hR) hc J
  have hnJ : ∀ (P : UntiltPoint Vp Λ K tb) (R : Subalgebra Λ K), R ∈ O' → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V₁ (extendByClosure O' I') P = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V₀ I' P := by
    intro P R hR hc
    rw [hat1 P R hR hc, hat0 P R hR hc, hcl R hR]
  have hn01 : ∀ (P : UntiltPoint Vp Λ K tb) (R : Subalgebra Λ K), R ∈ O' → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R → ∀ J : IdealSheaf Λ K,
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V₁ J P = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V₀ J P := by
    intro P R hR hc J
    rw [hat1 P R hR hc, hat0 P R hR hc]
  have key : ∀ P ∈ boundaryPoints (Vp := Vp) (t := tb) F O', ∀ Q, IsMonomialRadiusMove F om V₁ T P Q →
      (∃ R ∈ O', Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q R) ∧ IsMonomialRadiusMove F om V₀ T P Q := by
    intro P hP Q hM
    obtain ⟨R₀, hR₀O, hcP⟩ := hP.1.2.2.1
    rcases hM.1 with hom | hball
    · obtain ⟨R, hRV, hcP', hcQ⟩ := hOC V₁ T r₀ h1 P (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonStableModel.BoundaryPointsSupremum.boundaryPoints_mono F hO1.1 hP) Q hom
      obtain rfl := PointShadow.isCenter_unique hPt hv1 (hV₁W.1 hRV) (hV₁W.1 (hO1.1 hR₀O)) hcP' hcP
      exact ⟨⟨R, hR₀O, hcQ⟩, Or.inl hom, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonStableModel.BoundaryPointsSupremum.mem_boundaryPoints_of_isCenter F hM.2 (hO0.1 hR₀O) hcQ⟩
    · obtain ⟨⟨R, hRO, -, hcQ⟩, hb0⟩ :=
        hBall hBR K O Vp j F eqv hp hsc hAC V₁ V₀ O' T r₀ h1 h0 hO1 hO0 P hP Q true hball
      exact ⟨⟨R, hRO, hcQ⟩, Or.inr hb0, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonStableModel.BoundaryPointsSupremum.mem_boundaryPoints_of_isCenter F hM.2 (hO0.1 hRO) hcQ⟩
  have hTTT : ∀ P ∈ boundaryPoints (Vp := Vp) (t := tb) F O', ∀ Q, IsMonomialRadiusMove F om V₁ T P Q →
      Q ∈ boundaryPoints (Vp := Vp) (t := tb) F O' ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V₁ (extendByClosure O' I') Q = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V₁ (extendByClosure O' I') P := by
    intro P hP Q hM
    obtain ⟨⟨R, hRO, hcQ⟩, hM0⟩ := key P hP Q hM
    obtain ⟨R₀, hR₀O, hcP⟩ := hP.1.2.2.1
    refine ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonStableModel.BoundaryPointsSupremum.mem_boundaryPoints_of_isCenter F hM.2 hRO hcQ, ?_⟩
    rw [hnJ Q R hRO hcQ, hnJ P R₀ hR₀O hcP]
    exact hI'.2.2.2 P (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonStableModel.BoundaryPointsSupremum.boundaryPoints_mono F hO0.1 hP) Q hM0
  obtain ⟨D, J'', hD, hJ''st, -, hJ''eq⟩ := hW2 (extendByClosure O' I') (isCoherentIdeal_mono hQW.1 hV₁W.1)
    (gradingInvariantIdeal_mono F.G hQW.2.1 hV₁W.1) (isCosupportedIn_of_subset hQW.2.2 hV₁W.1)
  have hJ''O := hJ''eq (boundaryPoints (Vp := Vp) (t := tb) F O') (fun P hP => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonStableModel.BoundaryPointsSupremum.boundaryPoints_mono F hO1.1 hP) hTTT
  have hov : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.dominatingPart (normalizedBlowup V₁ J'') O' = Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.dominatingPart (normalizedBlowup V₀ I') O' := by
    refine hLoc hBR K O Vp j F hBE W₀ W₁ V₀ V₁ O' I' J'' D hW₀ hW₁ hV₀W hV₁W hO0 hO1 hI'.1 hJ''st.1 hI'.2.2.1
      hJ''st.2.2.1 hD (fun P hP => ?_)
    obtain ⟨R₀, hR₀O, hcP⟩ := hP.1.2.2.1
    rw [hJ''O P hP, hnJ P R₀ hR₀O hcP]
  have hsupT : ∀ P ∈ boundaryPoints (Vp := Vp) (t := tb) F O', ballSupNorm F V₁ T I₀ P = ballSupNorm F V₀ T I₀ P := by
    intro P hP
    unfold ballSupNorm
    congr 1
    ext t
    constructor
    · rintro ⟨Q, hb, rfl⟩
      obtain ⟨⟨R, hRO, -, hcQ⟩, hb0⟩ :=
        hBall hBR K O Vp j F eqv hp hsc hAC V₁ V₀ O' T r₀ h1 h0 hO1 hO0 P hP Q false hb
      exact ⟨Q, hb0, hn01 Q R hRO hcQ I₀⟩
    · rintro ⟨Q, hb, rfl⟩
      obtain ⟨⟨R, hRO, -, hcQ⟩, hb1⟩ :=
        hBall hBR K O Vp j F eqv hp hsc hAC V₀ V₁ O' T r₀ h0 h1 hO0 hO1 P hP Q false hb
      exact ⟨Q, hb1, (hn01 Q R hRO hcQ I₀).symm⟩
  refine ⟨J'', hJ''st, hov, ?_⟩
  intro R hR
  rw [hov] at hR
  obtain ⟨-, hprR⟩ := hsnc R hR
  have hV₀ne : V₀.Nonempty := hNE.mono hO0.1
  obtain ⟨hQc, hcl0⟩ := hMod.closeUp K j F W₀ V₀ I' hW₀ hV₀W hV₀ne h0.2.2.1 ⟨hI'.1, hI'.2.1, hI'.2.2.1⟩
  have hW₂ : F.IsBlowupModel (normalizedBlowup W₀ (extendByClosure V₀ I')) := hMod.isModel_blowup hW₀ hQc
  have hNb := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties Λ hBR hFN
  have vV0 : IsNormalVariety V₀ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.openSubsetIsVariety Λ hBR K V₀ W₀ hv0 hV₀W hV₀ne
  have hAopen : IsOpenSubspace (normalizedBlowup O' I') (normalizedBlowup W₀ (extendByClosure V₀ I')) := by
    rw [← hNb.congr (fun R hR => hcl0 R (hO0.1 hR))]
    exact (hNb.res hv0 hQc.1 (isOpenSubspace_trans hO0 hV₀W)).2
  have hRA : R ∈ normalizedBlowup O' I' := by
    rw [(hNb.res vV0 hI'.1 hO0).1]
    exact hR
  have hdomA : ∀ R' ∈ normalizedBlowup O' I', ∃ R₀ ∈ O', Dominates R' R₀ := by
    rintro R' ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩
    exact ⟨R₀, hR₀, hd⟩
  refine hPrin hBR K O Vp j F hBE W₀ W₁ _ V₀ V₁ O' (normalizedBlowup O' I') J₀ J₁ D₀ D₁ R hW₀ hW₁ hW₂ hV₀W hV₁W hO0 hO1 hAopen
    hdomA hJ0.1 hJ1.1 hJ0.2.2.1 hJ1.2.2.1 hD0 hD1 hRA hprR (fun P hP _ => ?_)
  rw [hJ1n P (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonStableModel.BoundaryPointsSupremum.boundaryPoints_mono F hO1.1 hP), hJ0n P (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonStableModel.BoundaryPointsSupremum.boundaryPoints_mono F hO0.1 hP), hsupT P hP, ← pow_mul, ← pow_mul, mul_comm]

end

section
variable (k : Type u) [CommRing k] [IsLocalRing k] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : k →+* κ) {eb mt : ℕ} (sb : Fin eb → k) (tb : Fin mt → k) (φ : k →+* k)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.CommonStableModel.existsCommonStableModelOverOpen_of_ballAgreesOnCommonOpen (hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization k) (hBall : BallAgreesOnCommonOpen k p κ red sb tb φ) (hLoc : NormalizedBlowupsAgreeOfNormPowEq k p κ red sb tb φ)
    (hPrin : IsPrincipalAtOfNormPowEq k p κ red sb tb φ) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red sb tb φ → ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K)
    (T : CubeTower B.F), BaseGermAxioms V tb B T → IsGoodPerfectValuation k p κ tb V B → IsAdmissibleBase k p tb B → ∀ (i r₀ : ℕ) (D : RadiusTorsorTower.RadiusTorsorFrame T i r₀),
    StablePrincipalization.ExistsCommonStableModelOverOpen D.X2.F (RadiusTorsorTower.torsorOpenMoves D V tb) (RadiusTorsorTower.IsTorsorEquivariant D V tb) κ := by
  intro hB K _ _ _ O _ _ _ V B T _ _ hBO i r₀ D
  have : FaithfulSMul k D.K₂ := by
    refine (faithfulSMul_iff_algebraMap_injective k D.K₂).2 ?_
    rw [IsScalarTower.algebraMap_eq k K D.K₂]
    exact (algebraMap K D.K₂).injective.comp (FaithfulSMul.algebraMap_injective k K)
  exact existsCommonStableModelOverOpen_of_frobeniusLiftBase hB hFN D.X2.F _ _ hBall hLoc hPrin (D.X2.pEq.trans hBO.1)
    (BaseBoundaryVariety.boundaryContainsParameters_frameOverBase (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase k hB) hBO.2.1 D.X2)

end

end CommonStableModel
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
