import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.TiltCorrespondenceConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.NormalizedBlowupCenters
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
universe u

def TransferEveryBase (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] : Prop :=
  ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) (red : Λ →+* kb) {e m : ℕ}
    (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) (hB : FrobeniusLiftBase Λ p kb red s t φ), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.SncAtCenterIffTiltSnc Vp Λ kb hB

def UnitBallTransferEveryBase (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] : Prop :=
  ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) (red : Λ →+* kb) {e m : ℕ}
    (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) (hB : FrobeniusLiftBase Λ p kb red s t φ), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.IdealNormsOnUnitBallEqTilt Vp Λ kb hB

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def HasPrincipalIffAtCorrespondingCenters (V : PerfectCompleteValuation p O) (Λ κ : Type u) [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p]
    {red₀ : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (_hB : FrobeniusLiftBase Λ p κ red₀ s t φ) : Prop :=
  MonicPolynomialsHaveRoots V → BoundedSeminormsArePullbacks V κ →
  ∀ (K Kb : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field Kb] [Algebra κ Kb] [FaithfulSMul κ Kb]
    (jj : ℕ) (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPairWithChartBasis V Λ K κ Kb t jj) (O' : PointSpace Λ K) (Ob : PointSpace κ Kb) (J : IdealSheaf Λ K) (Jb : IdealSheaf κ Kb)
    (L : IdealSheaf Λ K) (Lb : IdealSheaf κ Kb) (D : ℕ),
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.IsCoherentTiltPair T → T.IsMatchedIdealPair O' Ob J Jb → T.IsConstantOnPolydiscs O' Ob J Jb → 1 ≤ D →
    T.IsMatchedIdealPair O' Ob (idealPow L D) Lb → T.IsConstantOnPolydiscs O' Ob (idealPow L D) Lb → T.Fb.G.IsHomogeneousIdeal Ob Lb →
    ∀ (P : UntiltPoint V Λ K t) (τP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint V κ Kb) (R : Subalgebra Λ K) (Rb : Subalgebra κ Kb),
      T.Corresponds P τP → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsCenterOfUntiltPointIn (normalizedBlowup O' J) P R → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsCenterOfTiltPointIn (normalizedBlowup Ob Jb) τP Rb →
      (1 : K) ∉ pullback T.F.X T.F.π R → IsSncAt (pullback T.F.X T.F.π) R → IsSncAt (pullback T.Fb.X T.Fb.π) Rb →
      (IsPrincipalAt (pullback O' L) R ↔ IsPrincipalAt (pullback Ob Lb) Rb)
end

def HasPrincipalIffAtCorrespondingCentersForAllBases (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] : Prop :=
  ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) (red : Λ →+* kb) {e m : ℕ}
    (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) (hB : FrobeniusLiftBase Λ p kb red s t φ), HasPrincipalIffAtCorrespondingCenters Vp Λ kb hB

def HasCentersOfLiftedAndTiltIdeals (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] : Prop :=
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
      (∃ R ∈ normalizedBlowup yy.tiltData.T.F.X (liftIdeal yy I), IsCenter P₀ R) ∧
      (∀ R ∈ normalizedBlowup yy.tiltData.T.F.X (liftIdeal yy I), IsCenter P₀ R →
        R ∈ normalizedBlowup yy.tiltData.T.F.X (idealPow (liftIdeal yy I) D₁) ∧ (1 : yy.tiltData.Kh) ∉ pullback yy.tiltData.T.F.X yy.tiltData.T.F.π R) ∧
      (∃ Rb ∈ normalizedBlowup yy.tiltData.T.Fb.X Ib, TiltSncPrincipalIffOfMoveRefinement.IsTiltCenter τ Rb) ∧ (∃ w : LocalSeminorm Λ yy.tiltData.Kh, P₀.LiesOver w)

def HasCentersInNormalizedBlowups (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] : Prop :=
  ∀ (O : Type u) [CommRing O] [CharP O p]
  [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ) (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j)
  (eqv : PointSpace Λ KV → Prop) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ om,
  ∀ (I : IdealSheaf Λ KV), IsMonomialRadiusStable F om V Tv V I →
  ∀ (P : UntiltPoint Vp Λ KV t) (P' : UntiltPoint Vp Λ yy.tiltData.Kh t), P ∈ boundaryPoints (Vp := Vp) (t := t) F V → UntiltPointRestriction.IsRestriction yy.tiltData.ι P' P →
    (∃ τ : TiltPoint Vp kb yy.tiltData.Kb, yy.tiltData.T.Corresponds P' τ) → P' ∈ boundaryPoints (Vp := Vp) (t := t) yy.tiltData.T.F yy.tiltData.T.F.X →
    (∃ R ∈ normalizedBlowup V I, IsCenter P R) ∧ ∃ R ∈ normalizedBlowup yy.tiltData.T.F.X (liftIdeal yy I), IsCenter P' R

def HasSncPrincipalIffAtLiftCenters (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] : Prop :=
  ∀ (O : Type u) [CommRing O] [CharP O p]
  [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ) (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j)
  (eqv : PointSpace Λ KV → Prop) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ om,
  ∀ (I J : IdealSheaf Λ KV), IsMonomialRadiusStable F om V Tv V I → IsMonomialRadiusStable F om V Tv V J →
  ∀ (P : UntiltPoint Vp Λ KV t) (P' : UntiltPoint Vp Λ yy.tiltData.Kh t), P ∈ boundaryPoints (Vp := Vp) (t := t) F V → UntiltPointRestriction.IsRestriction yy.tiltData.ι P' P →
    (∃ τ : TiltPoint Vp kb yy.tiltData.Kb, yy.tiltData.T.Corresponds P' τ) → P' ∈ boundaryPoints (Vp := Vp) (t := t) yy.tiltData.T.F yy.tiltData.T.F.X →
    ∀ R ∈ normalizedBlowup V I, IsCenter P R → ∀ R' ∈ normalizedBlowup yy.tiltData.T.F.X (liftIdeal yy I), IsCenter P' R' →
      (IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R ↔ IsStrictNormalCrossingsPrincipal (pullback yy.tiltData.T.F.X yy.tiltData.T.F.π) R') ∧
      (IsPrincipalAt (pullback V J) R ↔ IsPrincipalAt (pullback yy.tiltData.T.F.X (liftIdeal yy J)) R')

def LiftedIdealIsIntegral (p : ℕ) [Fact p.Prime] (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] : Prop :=
  ∀ (O : Type u) [CommRing O] [CharP O p]
  [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ) (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j)
  (eqv : PointSpace Λ KV → Prop) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ om,
  ∀ J : IdealSheaf Λ KV, IsMonomialRadiusStable F om V Tv V J → ∀ R ∈ yy.tiltData.T.F.X, (liftIdeal yy J) R ⊆ (R : Set yy.tiltData.Kh)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.NormalizedBlowupCenters
