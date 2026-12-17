import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.ProductPullbackNormTransfer
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SncPrincipalTransfer
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
universe u
namespace TiltIdealCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TiltSncPrincipalIffOfMoveRefinement

def ExistsMatchedTiltIdealOfStable (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] : Prop := ∀ (O : Type u) [CommRing O] [CharP O p]
  [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ) (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j)
  (eqv : PointSpace Λ KV → Prop) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ om,
  ∀ (I : IdealSheaf Λ KV), IsMonomialRadiusStable F om V Tv V I →
    ∃ (D : ℕ) (Ib : IdealSheaf kb yy.tiltData.Kb), 1 ≤ D ∧ yy.tiltData.T.IsMatchedIdealPair yy.tiltData.T.F.X yy.tiltData.T.Fb.X (idealPow (liftIdeal yy I) D) Ib ∧
      yy.tiltData.T.IsConstantOnPolydiscs yy.tiltData.T.F.X yy.tiltData.T.Fb.X (idealPow (liftIdeal yy I) D) Ib ∧ yy.tiltData.T.Fb.G.IsHomogeneousIdeal yy.tiltData.T.Fb.X Ib

def TiltNormConstIffDominated (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] : Prop := ∀ (O : Type u) [CommRing O] [CharP O p]
  [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ) (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j)
  (eqv : PointSpace Λ KV → Prop) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ om,
  ∀ (Ib Jb : IdealSheaf kb yy.tiltData.Kb), IsCoherentIdeal yy.tiltData.T.Fb.X Ib → IsCosupportedIn yy.tiltData.T.Fb.X Ib (pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π) →
    IsCoherentIdeal yy.tiltData.T.Fb.X Jb → IsCosupportedIn yy.tiltData.T.Fb.X Jb (pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π) →
  ∀ (ζ : yy.A.Point) (z : TubeTiltPoint Vp yy.A) (τ : TiltPoint Vp kb yy.tiltData.Kb), ζ ∈ yy.A.F.tube yy.A.space → LiesOverSeminormPoint z.1 ζ →
    TiltPointRestriction.IsRestriction yy.ib z.1 τ →
    ((∃ Rb, IsCenterOfTiltPointIn (normalizedBlowup yy.tiltData.T.Fb.X Ib) τ Rb ∧ IsSncAt (pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π) Rb) →
      ((∀ (τ' : TiltPoint Vp kb yy.tiltData.Kb) (w wb : LocalSeminorm kb yy.tiltData.Kb), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.InTiltUnitBall (V := Vp) (pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π)
          (normalizedBlowup yy.tiltData.T.Fb.X Ib) τ τ' → τ.LiesOver w → τ'.LiesOver wb →
          Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealNorm yy.tiltData.T.Fb.X Jb wb = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealNorm yy.tiltData.T.Fb.X Jb w) ↔
        yy.A.IsDominatedAt (prodPullbackIdeal yy Ib) (prodPullbackIdeal yy Jb) ζ))

def TiltIdealNormEqPow (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] : Prop := ∀ (O : Type u) [CommRing O] [CharP O p]
  [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ) (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j)
  (eqv : PointSpace Λ KV → Prop) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ om,
  ∀ (L : IdealSheaf Λ KV), IsMonomialRadiusStable F om V Tv V L → ∀ (D : ℕ) (Lb : IdealSheaf kb yy.tiltData.Kb), 1 ≤ D → yy.tiltData.T.IsMatchedIdealPair yy.tiltData.T.F.X yy.tiltData.T.Fb.X (idealPow (liftIdeal yy L) D) Lb →
    yy.tiltData.T.IsConstantOnPolydiscs yy.tiltData.T.F.X yy.tiltData.T.Fb.X (idealPow (liftIdeal yy L) D) Lb →
    ∀ (P : UntiltPoint Vp Λ KV t) (P' : UntiltPoint Vp Λ yy.tiltData.Kh t) (τ : TiltPoint Vp kb yy.tiltData.Kb), P ∈ boundaryPoints (Vp := Vp) (t := t) F V →
      UntiltPointRestriction.IsRestriction yy.tiltData.ι P' P → yy.tiltData.T.Corresponds P' τ → ∀ wb : LocalSeminorm kb yy.tiltData.Kb, τ.LiesOver wb →
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealNorm yy.tiltData.T.Fb.X Lb wb = untiltIdealNorm V L P ^ D

def ConstOnDiscIffTiltNormConst (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] : Prop := ∀ (O : Type u) [CommRing O] [CharP O p]
  [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ) (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j)
  (eqv : PointSpace Λ KV → Prop) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ om,
  ∀ (I J : IdealSheaf Λ KV), IsMonomialRadiusStable F om V Tv V I → IsMonomialRadiusStable F om V Tv V J →
  ∀ (D₁ D₂ : ℕ) (Ib Jb : IdealSheaf kb yy.tiltData.Kb), 1 ≤ D₁ → 1 ≤ D₂ → yy.tiltData.T.IsMatchedIdealPair yy.tiltData.T.F.X yy.tiltData.T.Fb.X (idealPow (liftIdeal yy I) D₁) Ib →
    yy.tiltData.T.IsConstantOnPolydiscs yy.tiltData.T.F.X yy.tiltData.T.Fb.X (idealPow (liftIdeal yy I) D₁) Ib → yy.tiltData.T.Fb.G.IsHomogeneousIdeal yy.tiltData.T.Fb.X Ib →
    yy.tiltData.T.IsMatchedIdealPair yy.tiltData.T.F.X yy.tiltData.T.Fb.X (idealPow (liftIdeal yy J) D₂) Jb → yy.tiltData.T.IsConstantOnPolydiscs yy.tiltData.T.F.X yy.tiltData.T.Fb.X (idealPow (liftIdeal yy J) D₂) Jb →
    yy.tiltData.T.Fb.G.IsHomogeneousIdeal yy.tiltData.T.Fb.X Jb →
    ∀ (P : UntiltPoint Vp Λ KV t) (P' : UntiltPoint Vp Λ yy.tiltData.Kh t) (τ : TiltPoint Vp kb yy.tiltData.Kb), P ∈ boundaryPoints (Vp := Vp) (t := t) F V →
      UntiltPointRestriction.IsRestriction yy.tiltData.ι P' P → yy.tiltData.T.Corresponds P' τ → (∃ wb : LocalSeminorm kb yy.tiltData.Kb, τ.LiesOver wb) → (∀ R ∈ normalizedBlowup V I, IsCenter P R → IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R) →
      (∃ Rb, IsCenterOfTiltPointIn (normalizedBlowup yy.tiltData.T.Fb.X Ib) τ Rb ∧ IsSncAt (pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π) Rb) ∧
      (IsConstOnUnitBall F (normalizedBlowup V I) V J P ↔
        ∀ (τ' : TiltPoint Vp kb yy.tiltData.Kb) (w wb : LocalSeminorm kb yy.tiltData.Kb), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.InTiltUnitBall (V := Vp) (pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π)
          (normalizedBlowup yy.tiltData.T.Fb.X Ib) τ τ' → τ.LiesOver w → τ'.LiesOver wb →
          Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealNorm yy.tiltData.T.Fb.X Jb wb = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealNorm yy.tiltData.T.Fb.X Jb w)

def SncPrincipalIffTiltSncPrincipal (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] : Prop := ∀ (O : Type u) [CommRing O] [CharP O p]
  [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ) (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j)
  (eqv : PointSpace Λ KV → Prop) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ om,
  ∀ (I J : IdealSheaf Λ KV), IsMonomialRadiusStable F om V Tv V I → IsMonomialRadiusStable F om V Tv V J →
  ∀ (D₁ D₂ : ℕ) (Ib Jb : IdealSheaf kb yy.tiltData.Kb), 1 ≤ D₁ → 1 ≤ D₂ → yy.tiltData.T.IsMatchedIdealPair yy.tiltData.T.F.X yy.tiltData.T.Fb.X (idealPow (liftIdeal yy I) D₁) Ib →
    yy.tiltData.T.IsConstantOnPolydiscs yy.tiltData.T.F.X yy.tiltData.T.Fb.X (idealPow (liftIdeal yy I) D₁) Ib → yy.tiltData.T.Fb.G.IsHomogeneousIdeal yy.tiltData.T.Fb.X Ib →
    yy.tiltData.T.IsMatchedIdealPair yy.tiltData.T.F.X yy.tiltData.T.Fb.X (idealPow (liftIdeal yy J) D₂) Jb → yy.tiltData.T.IsConstantOnPolydiscs yy.tiltData.T.F.X yy.tiltData.T.Fb.X (idealPow (liftIdeal yy J) D₂) Jb →
    yy.tiltData.T.Fb.G.IsHomogeneousIdeal yy.tiltData.T.Fb.X Jb →
    ∀ (P : UntiltPoint Vp Λ KV t) (P' : UntiltPoint Vp Λ yy.tiltData.Kh t) (τ : TiltPoint Vp kb yy.tiltData.Kb), P ∈ boundaryPoints (Vp := Vp) (t := t) F V →
      UntiltPointRestriction.IsRestriction yy.tiltData.ι P' P → yy.tiltData.T.Corresponds P' τ → (∃ wb : LocalSeminorm kb yy.tiltData.Kb, τ.LiesOver wb) →
      ((∀ R ∈ normalizedBlowup V I, IsCenter P R → IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R ∧ IsPrincipalAt (pullback V J) R) ↔
        TiltSncPrincipalIffOfMoveRefinement.IsSncPrincipalOnTilt yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π Ib Jb τ)

def ExistsTiltIdealsMatchingStable (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] : Prop := ∀ (O : Type u) [CommRing O] [CharP O p]
  [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ) (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j)
  (eqv : PointSpace Λ KV → Prop) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ om,
  ∀ (I J : IdealSheaf Λ KV), IsMonomialRadiusStable F om V Tv V I → IsMonomialRadiusStable F om V Tv V J →
    ∃ (Ib Jb : IdealSheaf kb yy.tiltData.Kb) (D₁ D₂ : ℕ), 1 ≤ D₁ ∧ 1 ≤ D₂ ∧
      (∀ Wb ∈ ({Ib, Jb} : Set (IdealSheaf kb yy.tiltData.Kb)), IsCoherentIdeal yy.tiltData.T.Fb.X Wb ∧ yy.tiltData.T.Fb.G.IsHomogeneousIdeal yy.tiltData.T.Fb.X Wb ∧
        IsCosupportedIn yy.tiltData.T.Fb.X Wb (pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π)) ∧
      ∀ (P : UntiltPoint Vp Λ KV t) (P' : UntiltPoint Vp Λ yy.tiltData.Kh t) (τ : TiltPoint Vp kb yy.tiltData.Kb), P ∈ boundaryPoints (Vp := Vp) (t := t) F V →
        UntiltPointRestriction.IsRestriction yy.tiltData.ι P' P → yy.tiltData.T.toCompletionTiltPair.Corresponds P' τ → (∃ wb : LocalSeminorm kb yy.tiltData.Kb, τ.LiesOver wb) →
        TiltSncPrincipalIffOfMoveRefinement.idealNorm yy.tiltData.T.Fb.X Ib τ = untiltIdealNorm V I P ^ D₁ ∧ TiltSncPrincipalIffOfMoveRefinement.idealNorm yy.tiltData.T.Fb.X Jb τ = untiltIdealNorm V J P ^ D₂ ∧
        ((∀ R ∈ normalizedBlowup V I, IsCenter P R → IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R ∧ IsPrincipalAt (pullback V J) R) ↔
          TiltSncPrincipalIffOfMoveRefinement.IsSncPrincipalOnTilt yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π Ib Jb τ)

def ExistsAdmissibleIdealsMatchingTilt (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] : Prop := ∀ (O : Type u) [CommRing O] [CharP O p]
  [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ) (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j)
  (eqv : PointSpace Λ KV → Prop) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ om,
  ∀ (Ib Jb : IdealSheaf kb yy.tiltData.Kb),
    (∀ Wb ∈ ({Ib, Jb} : Set (IdealSheaf kb yy.tiltData.Kb)), IsCoherentIdeal yy.tiltData.T.Fb.X Wb ∧ yy.tiltData.T.Fb.G.IsHomogeneousIdeal yy.tiltData.T.Fb.X Wb ∧
      IsCosupportedIn yy.tiltData.T.Fb.X Wb (pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π)) →
    ∃ I₀ J₀ : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf kb yy.A.K, yy.A.F.IsAdmissibleIdeal yy.A.space I₀ ∧ yy.A.F.IsAdmissibleIdeal yy.A.space J₀ ∧
      ∀ (z : TubeTiltPoint Vp yy.A) (ζ : yy.A.Point) (τ : TiltPoint Vp kb yy.tiltData.Kb), ζ ∈ yy.A.F.tube yy.A.space → LiesOverSeminormPoint z.1 ζ →
        TiltPointRestriction.IsRestriction yy.ib z.1 τ →
        yy.A.idealNorm I₀ ζ = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TiltSncPrincipalIffOfMoveRefinement.idealNorm yy.tiltData.T.Fb.X Ib τ ∧ yy.A.idealNorm J₀ ζ = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TiltSncPrincipalIffOfMoveRefinement.idealNorm yy.tiltData.T.Fb.X Jb τ ∧
        (IsSncPrincipalOnTilt yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π Ib Jb τ ↔ IsSncPrincipalOnModel yy.A I₀ J₀ ζ)

def HasUntiltPointUnderBoundaryCenter (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] : Prop := ∀ (O : Type u) [CommRing O] [CharP O p]
  [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ) (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j)
  (eqv : PointSpace Λ KV → Prop) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ om,
  ∀ w ∈ yy.A.F.tube yy.A.space, ∀ R ∈ yy.A.space, w.HasCenterOn R → (1 : yy.A.K) ∉ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.pullback yy.A.F.X yy.A.F.π R →
    ∃ P, SeminormPointLiesOver yy w P

def OneIdealIsStable (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] : Prop := ∀ (O : Type u) [CommRing O] [CharP O p]
  [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ) (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j)
  (eqv : PointSpace Λ KV → Prop) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om omD : UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om omD → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ omD, yy.A.IsStable yy.A.oneIdeal

def SncPrincipalIffLiftSncPrincipal (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] : Prop := ∀ (O : Type u) [CommRing O] [CharP O p]
  [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ) (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j)
  (eqv : PointSpace Λ KV → Prop) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ om,
  ∀ (I J : IdealSheaf Λ KV), IsMonomialRadiusStable F om V Tv V I → IsMonomialRadiusStable F om V Tv V J →
  ∀ (P : UntiltPoint Vp Λ KV t) (P' : UntiltPoint Vp Λ yy.tiltData.Kh t), P ∈ boundaryPoints (Vp := Vp) (t := t) F V → UntiltPointRestriction.IsRestriction yy.tiltData.ι P' P →
    (∃ τ : TiltPoint Vp kb yy.tiltData.Kb, yy.tiltData.T.Corresponds P' τ) → P' ∈ boundaryPoints (Vp := Vp) (t := t) yy.tiltData.T.F yy.tiltData.T.F.X →
    untiltIdealNorm yy.tiltData.T.F.X (liftIdeal yy J) P' = untiltIdealNorm V J P ∧
    ((∀ R ∈ normalizedBlowup V I, IsCenter P R → IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R ∧ IsPrincipalAt (pullback V J) R) ↔
      ∀ R ∈ normalizedBlowup yy.tiltData.T.F.X (liftIdeal yy I), IsCenter P' R →
        IsStrictNormalCrossingsPrincipal (pullback yy.tiltData.T.F.X yy.tiltData.T.F.π) R ∧ IsPrincipalAt (pullback yy.tiltData.T.F.X (liftIdeal yy J)) R)

def ExistsCanonicalLiftInBoundaryTube (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] : Prop := ∀ (O : Type u) [CommRing O] [CharP O p]
  [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ) (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j)
  (eqv : PointSpace Λ KV → Prop) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ om,
  ∀ (P : UntiltPoint Vp Λ KV t) (P' : UntiltPoint Vp Λ yy.tiltData.Kh t) (τ : TiltPoint Vp kb yy.tiltData.Kb), P ∈ boundaryPoints (Vp := Vp) (t := t) F V →
      UntiltPointRestriction.IsRestriction yy.tiltData.ι P' P → yy.tiltData.T.Corresponds P' τ → (∃ wb : LocalSeminorm kb yy.tiltData.Kb, τ.LiesOver wb) →
    ∃ (P₀ : UntiltPoint Vp Λ yy.tiltData.Kh t) (w : LocalSeminorm Λ yy.tiltData.Kh), UntiltPointRestriction.IsRestriction yy.tiltData.ι P₀ P ∧ yy.tiltData.T.Corresponds P₀ τ ∧
      P₀ ∈ boundaryPoints (Vp := Vp) (t := t) yy.tiltData.T.F yy.tiltData.T.F.X ∧ P₀.LiesOver w ∧ w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube yy.tiltData.T.F yy.tiltData.T.F.X

def LiftIdealPowNormEq (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] : Prop := ∀ (O : Type u) [CommRing O] [CharP O p]
  [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ) (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j)
  (eqv : PointSpace Λ KV → Prop) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ om,
  ∀ (L : IdealSheaf Λ KV), IsMonomialRadiusStable F om V Tv V L → ∀ (D : ℕ) (w : LocalSeminorm Λ yy.tiltData.Kh), w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube yy.tiltData.T.F yy.tiltData.T.F.X →
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealNorm yy.tiltData.T.F.X (idealPow (liftIdeal yy L) D) w = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealNorm yy.tiltData.T.F.X (liftIdeal yy L) w ^ D

def ConstOnDiscIffLiftConstOnDisc (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] : Prop := ∀ (O : Type u) [CommRing O] [CharP O p]
  [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ) (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j)
  (eqv : PointSpace Λ KV → Prop) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ om,
  ∀ (I J : IdealSheaf Λ KV), IsMonomialRadiusStable F om V Tv V I → IsMonomialRadiusStable F om V Tv V J →
  ∀ (P : UntiltPoint Vp Λ KV t) (P' : UntiltPoint Vp Λ yy.tiltData.Kh t), P ∈ boundaryPoints (Vp := Vp) (t := t) F V → UntiltPointRestriction.IsRestriction yy.tiltData.ι P' P →
    (∃ τ : TiltPoint Vp kb yy.tiltData.Kb, yy.tiltData.T.Corresponds P' τ) → P' ∈ boundaryPoints (Vp := Vp) (t := t) yy.tiltData.T.F yy.tiltData.T.F.X →
    ((∀ R ∈ normalizedBlowup V I, IsCenter P R → IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R) →
      (IsConstOnUnitBall F (normalizedBlowup V I) V J P ↔
        IsConstOnUnitBall yy.tiltData.T.F (normalizedBlowup yy.tiltData.T.F.X (liftIdeal yy I)) yy.tiltData.T.F.X (liftIdeal yy J) P'))

def ConstOnBallIffDominatedAdmissible (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] : Prop := ∀ (O : Type u) [CommRing O] [CharP O p]
  [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ) (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j)
  (eqv : PointSpace Λ KV → Prop) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ om,
  ∀ (I J : IdealSheaf Λ KV), IsMonomialRadiusStable F om V Tv V I → IsMonomialRadiusStable F om V Tv V J →
    ∃ I₀ J₀ : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf kb yy.A.K, yy.A.F.IsAdmissibleIdeal yy.A.space I₀ ∧ yy.A.F.IsAdmissibleIdeal yy.A.space J₀ ∧ IsMatchedUpToPowers yy.A (SeminormPointLiesOver yy) V I I₀ ∧
      IsMatchedUpToPowers yy.A (SeminormPointLiesOver yy) V J J₀ ∧ ∀ ζ P, SeminormPointLiesOver yy ζ P → (∀ R ∈ normalizedBlowup V I, IsCenter P R → IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R) →
      (IsConstOnUnitBall F (normalizedBlowup V I) V J P ↔ yy.A.IsDominatedAt I₀ J₀ ζ)

def ConstOnBallIffDominated (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] : Prop := ∀ (O : Type u) [CommRing O] [CharP O p]
  [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ) (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j)
  (eqv : PointSpace Λ KV → Prop) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ om,
  (∀ (I J : IdealSheaf Λ KV) (I' J' : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf kb yy.A.K), IsMonomialRadiusStable F om V Tv V I → IsMonomialRadiusStable F om V Tv V J →
    yy.A.IsStable I' → yy.A.IsStable J' → IsMatchedUpToPowers yy.A (SeminormPointLiesOver yy) V I I' → IsMatchedUpToPowers yy.A (SeminormPointLiesOver yy) V J J' →
    ∀ ζ P, SeminormPointLiesOver yy ζ P → (∀ R ∈ normalizedBlowup V I, IsCenter P R → IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R) →
    (IsConstOnUnitBall F (normalizedBlowup V I) V J P ↔ yy.A.IsDominatedAt I' J' ζ))

def LiftSncPrincipalIffTiltSncPrincipal (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] : Prop :=
  ∀ (O : Type u) [CommRing O] [CharP O p]
  [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ) (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j)
  (eqv : PointSpace Λ KV → Prop) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ om,
  ∀ (I J : IdealSheaf Λ KV), IsMonomialRadiusStable F om V Tv V I → IsMonomialRadiusStable F om V Tv V J →
  ∀ (D₁ D₂ : ℕ) (Ib Jb : IdealSheaf kb yy.tiltData.Kb), 1 ≤ D₁ → 1 ≤ D₂ → yy.tiltData.T.IsMatchedIdealPair yy.tiltData.T.F.X yy.tiltData.T.Fb.X (idealPow (liftIdeal yy I) D₁) Ib →
    yy.tiltData.T.IsConstantOnPolydiscs yy.tiltData.T.F.X yy.tiltData.T.Fb.X (idealPow (liftIdeal yy I) D₁) Ib → yy.tiltData.T.Fb.G.IsHomogeneousIdeal yy.tiltData.T.Fb.X Ib →
    yy.tiltData.T.IsMatchedIdealPair yy.tiltData.T.F.X yy.tiltData.T.Fb.X (idealPow (liftIdeal yy J) D₂) Jb → yy.tiltData.T.IsConstantOnPolydiscs yy.tiltData.T.F.X yy.tiltData.T.Fb.X (idealPow (liftIdeal yy J) D₂) Jb →
    yy.tiltData.T.Fb.G.IsHomogeneousIdeal yy.tiltData.T.Fb.X Jb →
    ∀ (P : UntiltPoint Vp Λ KV t) (P₀ : UntiltPoint Vp Λ yy.tiltData.Kh t) (τ : TiltPoint Vp kb yy.tiltData.Kb), P ∈ boundaryPoints (Vp := Vp) (t := t) F V →
      UntiltPointRestriction.IsRestriction yy.tiltData.ι P₀ P → yy.tiltData.T.Corresponds P₀ τ → (∃ wb : LocalSeminorm kb yy.tiltData.Kb, τ.LiesOver wb) → P₀ ∈ boundaryPoints (Vp := Vp) (t := t) yy.tiltData.T.F yy.tiltData.T.F.X →
      ((∀ R ∈ normalizedBlowup yy.tiltData.T.F.X (liftIdeal yy I), IsCenter P₀ R →
        IsStrictNormalCrossingsPrincipal (pullback yy.tiltData.T.F.X yy.tiltData.T.F.π) R ∧ IsPrincipalAt (pullback yy.tiltData.T.F.X (liftIdeal yy J)) R) ↔
        TiltSncPrincipalIffOfMoveRefinement.IsSncPrincipalOnTilt yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π Ib Jb τ)

def LiftConstOnDiscIffTiltNormConst (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] : Prop := ∀ (O : Type u) [CommRing O]
  [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ) (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j)
  (eqv : PointSpace Λ KV → Prop) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ om,
  ∀ (I J : IdealSheaf Λ KV), IsMonomialRadiusStable F om V Tv V I → IsMonomialRadiusStable F om V Tv V J →
  ∀ (D₁ D₂ : ℕ) (Ib Jb : IdealSheaf kb yy.tiltData.Kb), 1 ≤ D₁ → 1 ≤ D₂ → yy.tiltData.T.IsMatchedIdealPair yy.tiltData.T.F.X yy.tiltData.T.Fb.X (idealPow (liftIdeal yy I) D₁) Ib →
    yy.tiltData.T.IsConstantOnPolydiscs yy.tiltData.T.F.X yy.tiltData.T.Fb.X (idealPow (liftIdeal yy I) D₁) Ib → yy.tiltData.T.Fb.G.IsHomogeneousIdeal yy.tiltData.T.Fb.X Ib →
    yy.tiltData.T.IsMatchedIdealPair yy.tiltData.T.F.X yy.tiltData.T.Fb.X (idealPow (liftIdeal yy J) D₂) Jb → yy.tiltData.T.IsConstantOnPolydiscs yy.tiltData.T.F.X yy.tiltData.T.Fb.X (idealPow (liftIdeal yy J) D₂) Jb →
    yy.tiltData.T.Fb.G.IsHomogeneousIdeal yy.tiltData.T.Fb.X Jb →
    ∀ (P : UntiltPoint Vp Λ KV t) (P₀ : UntiltPoint Vp Λ yy.tiltData.Kh t) (τ : TiltPoint Vp kb yy.tiltData.Kb), P ∈ boundaryPoints (Vp := Vp) (t := t) F V →
      UntiltPointRestriction.IsRestriction yy.tiltData.ι P₀ P → yy.tiltData.T.Corresponds P₀ τ → (∃ wb : LocalSeminorm kb yy.tiltData.Kb, τ.LiesOver wb) → P₀ ∈ boundaryPoints (Vp := Vp) (t := t) yy.tiltData.T.F yy.tiltData.T.F.X → (∀ R ∈ normalizedBlowup V I, IsCenter P R → IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R) →
      (∃ Rb, IsCenterOfTiltPointIn (normalizedBlowup yy.tiltData.T.Fb.X Ib) τ Rb ∧ IsSncAt (pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π) Rb) ∧
      (IsConstOnUnitBall yy.tiltData.T.F (normalizedBlowup yy.tiltData.T.F.X (liftIdeal yy I)) yy.tiltData.T.F.X (liftIdeal yy J) P₀ ↔
        ∀ (τ' : TiltPoint Vp kb yy.tiltData.Kb) (w wb : LocalSeminorm kb yy.tiltData.Kb), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.InTiltUnitBall (V := Vp) (pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π)
          (normalizedBlowup yy.tiltData.T.Fb.X Ib) τ τ' → τ.LiesOver w → τ'.LiesOver wb →
          Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealNorm yy.tiltData.T.Fb.X Jb wb = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealNorm yy.tiltData.T.Fb.X Jb w)

def TiltNormEqAndSncPrincipalIff (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] : Prop := ∀ (O : Type u) [CommRing O] [CharP O p]
  [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ) (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j)
  (eqv : PointSpace Λ KV → Prop) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ om,
  ∀ (Ib Jb : IdealSheaf kb yy.tiltData.Kb), IsCoherentIdeal yy.tiltData.T.Fb.X Ib → IsCosupportedIn yy.tiltData.T.Fb.X Ib (pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π) →
    IsCoherentIdeal yy.tiltData.T.Fb.X Jb → IsCosupportedIn yy.tiltData.T.Fb.X Jb (pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π) →
  ∀ (ζ : yy.A.Point) (z : TubeTiltPoint Vp yy.A) (τ : TiltPoint Vp kb yy.tiltData.Kb), ζ ∈ yy.A.F.tube yy.A.space → LiesOverSeminormPoint z.1 ζ →
    TiltPointRestriction.IsRestriction yy.ib z.1 τ →
    (∀ wb : LocalSeminorm kb yy.tiltData.Kb, τ.LiesOver wb → yy.A.idealNorm (prodPullbackIdeal yy Ib) ζ = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealNorm yy.tiltData.T.Fb.X Ib wb) ∧
    ((∃ Rb, IsCenterOfTiltPointIn (normalizedBlowup yy.tiltData.T.Fb.X Ib) τ Rb ∧ IsSncAt (pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π) Rb ∧
        IsPrincipalAt (pullback yy.tiltData.T.Fb.X Jb) Rb) ↔
      ∃ R', Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.IsCenterOnBlowup yy.A.F (prodPullbackIdeal yy Ib) ζ R' ∧ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsSimpleNormalCrossingsAt yy.A.boundaryIdeal R' ∧
        Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsPrincipalAt (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.pullback yy.A.space (prodPullbackIdeal yy Jb)) R')

def ProjIdealIsAdmissible (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] : Prop := ∀ (O : Type u) [CommRing O] [CharP O p]
  [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ) (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j)
  (eqv : PointSpace Λ KV → Prop) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ om,
  ∀ Jb : IdealSheaf kb yy.tiltData.Kb, IsCoherentIdeal yy.tiltData.T.Fb.X Jb → yy.tiltData.T.Fb.G.IsHomogeneousIdeal yy.tiltData.T.Fb.X Jb →
    IsCosupportedIn yy.tiltData.T.Fb.X Jb (pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π) → yy.A.F.IsAdmissibleIdeal yy.A.space (prodPullbackIdeal yy Jb)

def ExistsTiltPointOverBoundaryTube (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] : Prop := ∀ (O : Type u) [CommRing O] [CharP O p]
  [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ) (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j)
  (eqv : PointSpace Λ KV → Prop) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ om,
  ∀ w ∈ yy.A.F.tube {R | R ∈ yy.A.F.X ∧ (1 : yy.A.K) ∉ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.pullback yy.A.F.X yy.A.F.π R},
    ∃ z : TiltPoint Vp kb yy.A.K, LiesOverSeminormPoint z w

def NormalizedBlowupUnitIdealEq (p : ℕ) [Fact p.Prime] (Λ : Type u) [CommRing Λ] : Prop := ∀ (KV : Type u) [Field KV] [Algebra Λ KV]
  [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j) (eqv : PointSpace Λ KV → Prop) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ),
  WindowHypotheses (p := p) F eqv V Tv r₀ → normalizedBlowup V (unitIdeal : IdealSheaf Λ KV) = V

end TiltIdealCorrespondence
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
