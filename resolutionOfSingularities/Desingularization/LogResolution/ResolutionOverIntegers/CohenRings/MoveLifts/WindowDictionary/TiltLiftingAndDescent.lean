import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.SncPrincipalTransfer
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

universe u

namespace TiltIdealCorrespondence

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.TiltSncPrincipalIffOfMoveRefinement

def ExistsTiltIdealOfStable (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] :
    Prop := ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ) (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ}
  (F : EquivariantBoundaryVariety Λ KV j) (eqv : PointSpace Λ KV → Prop) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ om,
  ∀ I' : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf kb yy.A.K, yy.A.IsStable I' →
    ∃ (Ib : IdealSheaf kb yy.tiltData.Kb) (e : ℕ), 1 ≤ e ∧ IsCoherentIdeal yy.tiltData.T.Fb.X Ib ∧ yy.tiltData.T.Fb.G.IsHomogeneousIdeal yy.tiltData.T.Fb.X Ib ∧
      IsCosupportedIn yy.tiltData.T.Fb.X Ib (pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π) ∧
      (∀ (ζ : yy.A.Point) (z : TubeTiltPoint Vp yy.A) (τ : TiltPoint Vp kb yy.tiltData.Kb) (wb : LocalSeminorm kb yy.tiltData.Kb), ζ ∈ yy.A.F.tube yy.A.space →
        LiesOverSeminormPoint z.1 ζ → TiltPointRestriction.IsRestriction yy.ib z.1 τ → τ.LiesOver wb → yy.A.idealNorm I' ζ ^ e = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealNorm yy.tiltData.T.Fb.X Ib wb) ∧
      (∀ (P Q : UntiltPoint Vp Λ yy.tiltData.Kh t) (r : ℝ) (τ τ' : TiltPoint Vp kb yy.tiltData.Kb) (w w' : LocalSeminorm kb yy.tiltData.Kb),
        yy.tiltData.T.IsUniformizerNorm P r → yy.tiltData.T.InClosedBall P Q r → yy.tiltData.T.Corresponds P τ → yy.tiltData.T.Corresponds Q τ' →
        τ.LiesOver w → τ'.LiesOver w' → Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealNorm yy.tiltData.T.Fb.X Ib w = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealNorm yy.tiltData.T.Fb.X Ib w') ∧
      (∀ (P : UntiltPoint Vp Λ KV t) (P₁ P₂ : UntiltPoint Vp Λ yy.tiltData.Kh t) (R : Subalgebra Λ yy.tiltData.Kh) (τ₁ τ₂ : TiltPoint Vp kb yy.tiltData.Kb)
          (w₁ w₂ : LocalSeminorm kb yy.tiltData.Kb), P ∈ boundaryPoints (Vp := Vp) (t := t) F V → UntiltPointRestriction.IsRestriction yy.tiltData.ι P₁ P →
        UntiltPointRestriction.IsRestriction yy.tiltData.ι P₂ P → R ∈ yy.tiltData.T.F.X → HasSameGeometricCenter P₁ P₂ R → yy.tiltData.T.Corresponds P₁ τ₁ →
        yy.tiltData.T.Corresponds P₂ τ₂ → τ₁.LiesOver w₁ → τ₂.LiesOver w₂ → Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealNorm yy.tiltData.T.Fb.X Ib w₁ = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealNorm yy.tiltData.T.Fb.X Ib w₂)

def ExistsBaseIdealOfTiltIdeal (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] :
    Prop := ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ) (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ}
  (F : EquivariantBoundaryVariety Λ KV j) (eqv : PointSpace Λ KV → Prop) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ om,
  ∀ Ib : IdealSheaf kb yy.tiltData.Kb, IsCoherentIdeal yy.tiltData.T.Fb.X Ib → yy.tiltData.T.Fb.G.IsHomogeneousIdeal yy.tiltData.T.Fb.X Ib →
    IsCosupportedIn yy.tiltData.T.Fb.X Ib (pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π) →
    (∀ (P Q : UntiltPoint Vp Λ yy.tiltData.Kh t) (r : ℝ) (τ τ' : TiltPoint Vp kb yy.tiltData.Kb) (w w' : LocalSeminorm kb yy.tiltData.Kb),
        yy.tiltData.T.IsUniformizerNorm P r → yy.tiltData.T.InClosedBall P Q r → yy.tiltData.T.Corresponds P τ → yy.tiltData.T.Corresponds Q τ' →
        τ.LiesOver w → τ'.LiesOver w' → Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealNorm yy.tiltData.T.Fb.X Ib w = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealNorm yy.tiltData.T.Fb.X Ib w') →
    (∀ (P : UntiltPoint Vp Λ KV t) (P₁ P₂ : UntiltPoint Vp Λ yy.tiltData.Kh t) (R : Subalgebra Λ yy.tiltData.Kh) (τ₁ τ₂ : TiltPoint Vp kb yy.tiltData.Kb)
          (w₁ w₂ : LocalSeminorm kb yy.tiltData.Kb), P ∈ boundaryPoints (Vp := Vp) (t := t) F V → UntiltPointRestriction.IsRestriction yy.tiltData.ι P₁ P →
        UntiltPointRestriction.IsRestriction yy.tiltData.ι P₂ P → R ∈ yy.tiltData.T.F.X → HasSameGeometricCenter P₁ P₂ R → yy.tiltData.T.Corresponds P₁ τ₁ →
        yy.tiltData.T.Corresponds P₂ τ₂ → τ₁.LiesOver w₁ → τ₂.LiesOver w₂ → Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealNorm yy.tiltData.T.Fb.X Ib w₁ = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealNorm yy.tiltData.T.Fb.X Ib w₂) →
    ∃ (I : IdealSheaf Λ KV) (D : ℕ), 1 ≤ D ∧ IsCoherentIdeal V I ∧ F.G.IsHomogeneousIdeal V I ∧ IsCosupportedIn V I (pullback F.X F.π) ∧
      ∀ (P : UntiltPoint Vp Λ KV t) (P' : UntiltPoint Vp Λ yy.tiltData.Kh t) (τ : TiltPoint Vp kb yy.tiltData.Kb) (wb : LocalSeminorm kb yy.tiltData.Kb),
        P ∈ boundaryPoints (Vp := Vp) (t := t) F V → UntiltPointRestriction.IsRestriction yy.tiltData.ι P' P → yy.tiltData.T.Corresponds P' τ → τ.LiesOver wb →
        untiltIdealNorm V I P = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealNorm yy.tiltData.T.Fb.X Ib wb ^ D

def ExistsHomogeneousIdealOfStableAt (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] :
    Prop := ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ) (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ}
  (F : EquivariantBoundaryVariety Λ KV j) (eqv : PointSpace Λ KV → Prop) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ om,
  ∀ J' : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf kb yy.A.K, yy.A.IsStable J' → ∃ (J : IdealSheaf Λ KV) (D : ℕ), 1 ≤ D ∧
    IsCoherentIdeal V J ∧ F.G.IsHomogeneousIdeal V J ∧ IsCosupportedIn V J (pullback F.X F.π) ∧
    ∀ ζ P, SeminormPointLiesOver yy ζ P → untiltIdealNorm V J P = yy.A.idealNorm J' ζ ^ D

def StableNormConstAlongMovesAt (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] :
    Prop := ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ) (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ}
  (F : EquivariantBoundaryVariety Λ KV j) (eqv : PointSpace Λ KV → Prop) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ om,
  ∀ J' : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf kb yy.A.K, yy.A.IsStable J' → ∀ (z z' : TubeTiltPoint Vp yy.A) (w w' : yy.A.Point),
    (yy.dict.omY z z' ∨ yy.dict.torY z z') → LiesOverSeminormPoint z.1 w → LiesOverSeminormPoint z'.1 w' → yy.A.idealNorm J' w' = yy.A.idealNorm J' w

def ExistsTorusStableIdealOfStable (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] :
    Prop := ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ) (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ}
  (F : EquivariantBoundaryVariety Λ KV j) (eqv : PointSpace Λ KV → Prop) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ om,
  ∀ J' : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf kb yy.A.K, yy.A.IsStable J' → ∃ (J : IdealSheaf Λ KV) (D : ℕ), 1 ≤ D ∧
    IsMonomialRadiusStable F om V Tv V J ∧ ∀ ζ P, SeminormPointLiesOver yy ζ P → untiltIdealNorm V J P = yy.A.idealNorm J' ζ ^ D

def SncPrincipalIffAdmissibleSnc (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] :
    Prop := ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ) (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ}
  (F : EquivariantBoundaryVariety Λ KV j) (eqv : PointSpace Λ KV → Prop) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ om,
  ∀ (I J : IdealSheaf Λ KV), IsMonomialRadiusStable F om V Tv V I → IsMonomialRadiusStable F om V Tv V J →
    ∃ I₀ J₀ : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf kb yy.A.K, yy.A.F.IsAdmissibleIdeal yy.A.space I₀ ∧ yy.A.F.IsAdmissibleIdeal yy.A.space J₀ ∧
      IsMatchedUpToPowers yy.A (SeminormPointLiesOver yy) V I I₀ ∧ IsMatchedUpToPowers yy.A (SeminormPointLiesOver yy) V J J₀ ∧ ∀ ζ P, SeminormPointLiesOver yy ζ P →
      ((∀ R ∈ normalizedBlowup V I, IsCenter P R → IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R ∧ IsPrincipalAt (pullback V J) R) ↔ IsSncPrincipalOnModel yy.A I₀ J₀ ζ)

def HasSncPrincipalIffTiltCenterSncPrincipal (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] :
    Prop := ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ) (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ}
  (F : EquivariantBoundaryVariety Λ KV j) (eqv : PointSpace Λ KV → Prop) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ om,
  ∀ (I J : IdealSheaf Λ KV) (I' J' : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf kb yy.A.K), IsMonomialRadiusStable F om V Tv V I → IsMonomialRadiusStable F om V Tv V J →
    yy.A.IsStable I' → yy.A.IsStable J' → IsMatchedUpToPowers yy.A (SeminormPointLiesOver yy) V I I' → IsMatchedUpToPowers yy.A (SeminormPointLiesOver yy) V J J' →
    ∀ ζ P, SeminormPointLiesOver yy ζ P →
    ((∀ R ∈ normalizedBlowup V I, IsCenter P R → IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R ∧ IsPrincipalAt (pullback V J) R) ↔
      ∃ R', Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.IsCenterOnBlowup yy.A.F I' ζ R' ∧ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsSimpleNormalCrossingsAt yy.A.boundaryIdeal R' ∧
        Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsPrincipalAt (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.pullback yy.A.space J') R')

def ConstOnDiscIffDominated (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] :
    Prop := ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ) (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ}
  (F : EquivariantBoundaryVariety Λ KV j) (eqv : PointSpace Λ KV → Prop) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ om,
  (∀ (I J : IdealSheaf Λ KV) (I' J' : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf kb yy.A.K), IsMonomialRadiusStable F om V Tv V I → IsMonomialRadiusStable F om V Tv V J →
    yy.A.IsStable I' → yy.A.IsStable J' → IsMatchedUpToPowers yy.A (SeminormPointLiesOver yy) V I I' → IsMatchedUpToPowers yy.A (SeminormPointLiesOver yy) V J J' →
    ∀ ζ P, SeminormPointLiesOver yy ζ P → (∀ R ∈ normalizedBlowup V I, IsCenter P R → IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R) →
    (IsConstOnUnitBall F (normalizedBlowup V I) V J P ↔ yy.A.IsDominatedAt I' J' ζ)) ∧
  ∀ (J : IdealSheaf Λ KV) (J' : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf kb yy.A.K), IsMonomialRadiusStable F om V Tv V J → yy.A.IsStable J' →
    IsMatchedUpToPowers yy.A (SeminormPointLiesOver yy) V J J' → ∀ ζ P, SeminormPointLiesOver yy ζ P → (IsConstOnUnitBall F V V J P ↔ yy.A.IsDominatedAt yy.A.oneIdeal J' ζ)

def SncConditionIffOfNormPowEq (kb : Type u) [Field kb] : Prop := ∀ (A : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LocalizedFrame kb) (I₁ I₂ J₁ J₂ : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf kb A.K)
  (a b c d : ℕ),
  A.F.IsAdmissibleIdeal A.space I₁ → A.F.IsAdmissibleIdeal A.space I₂ → A.F.IsAdmissibleIdeal A.space J₁ → A.F.IsAdmissibleIdeal A.space J₂ → 1 ≤ a → 1 ≤ b → 1 ≤ c → 1 ≤ d →
  (∀ w ∈ A.F.tube A.space, A.idealNorm I₁ w ^ a = A.idealNorm I₂ w ^ b) → (∀ w ∈ A.F.tube A.space, A.idealNorm J₁ w ^ c = A.idealNorm J₂ w ^ d) →
  ∀ w ∈ A.F.tube A.space, (IsSncPrincipalOnModel A I₁ J₁ w ↔ IsSncPrincipalOnModel A I₂ J₂ w)

end TiltIdealCorrespondence

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
