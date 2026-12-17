import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.TiltGaussPointNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

universe u

def TiltSeminormPointsCover : Prop := ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ)
  (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j) (eqv : PointSpace Λ KV → Prop)
  (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ om,
  (∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F V, ∃ ζ, SeminormPointLiesOver yy ζ P) ∧
  (∀ ζ P, SeminormPointLiesOver yy ζ P → ζ ∈ yy.A.F.tube yy.A.space ∧ P ∈ boundaryPoints (Vp := Vp) (t := t) F V ∧
    yy.A.idealNorm yy.A.F.π ζ = untiltIdealNorm F.X F.π P) ∧
  ∀ R ∈ yy.A.space, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsSimpleNormalCrossingsAt yy.A.boundaryIdeal R

def TiltStableIdealLifts : Prop := ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ)
  (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j) (eqv : PointSpace Λ KV → Prop)
  (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ om,
  ∀ J, IsMonomialRadiusStable F om V Tv V J →
    ∃ (J' : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf kb yy.A.K) (D : ℕ), yy.A.IsStable J' ∧ IsMatchedWithExponent yy.A (SeminormPointLiesOver yy) V J J' D

def TiltStableIdealDescends : Prop := ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ)
  (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j) (eqv : PointSpace Λ KV → Prop)
  (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ om,
  ∀ J' : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf kb yy.A.K, yy.A.IsStable J' → ∃ (J : IdealSheaf Λ KV) (D : ℕ), 1 ≤ D ∧
    IsMonomialRadiusStable F om V Tv V J ∧ ∀ ζ P, SeminormPointLiesOver yy ζ P → untiltIdealNorm V J P = yy.A.idealNorm J' ζ ^ D

def TiltSupremumLifts : Prop := ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ)
  (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j) (eqv : PointSpace Λ KV → Prop)
  (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ om,
  ∀ J₁, IsCoherentIdeal V J₁ → F.G.IsHomogeneousIdeal V J₁ → IsCosupportedIn V J₁ (pullback F.X F.π) →
    ∃ (JG : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf kb yy.A.K) (D : ℕ), 1 ≤ D ∧ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsCoherentIdeal yy.A.space JG ∧ yy.A.F.G.IsHomogeneousIdeal yy.A.space JG ∧
      Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsCosupportedIn yy.A.space JG yy.A.boundaryIdeal ∧ ∀ ζ P, SeminormPointLiesOver yy ζ P → yy.A.idealNorm JG ζ = ballSupNorm F V Tv J₁ P ^ D

def TiltSncPrincipalIff : Prop := ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ)
  (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j) (eqv : PointSpace Λ KV → Prop)
  (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ om,
  ∀ (I J : IdealSheaf Λ KV) (I' J' : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf kb yy.A.K), IsMonomialRadiusStable F om V Tv V I → IsMonomialRadiusStable F om V Tv V J →
    yy.A.IsStable I' → yy.A.IsStable J' → IsMatchedUpToPowers yy.A (SeminormPointLiesOver yy) V I I' → IsMatchedUpToPowers yy.A (SeminormPointLiesOver yy) V J J' →
    ∀ ζ P, SeminormPointLiesOver yy ζ P →
    ((∀ R ∈ normalizedBlowup V I, IsCenter P R → IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R ∧ IsPrincipalAt (pullback V J) R) ↔
      ∃ R', Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.IsCenterOnBlowup yy.A.F I' ζ R' ∧ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsSimpleNormalCrossingsAt yy.A.boundaryIdeal R' ∧ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsPrincipalAt (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.pullback yy.A.space J') R')

def TiltConstOnBallIffDominated : Prop := ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ)
  (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j) (eqv : PointSpace Λ KV → Prop)
  (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ om,
  (∀ (I J : IdealSheaf Λ KV) (I' J' : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf kb yy.A.K), IsMonomialRadiusStable F om V Tv V I → IsMonomialRadiusStable F om V Tv V J →
    yy.A.IsStable I' → yy.A.IsStable J' → IsMatchedUpToPowers yy.A (SeminormPointLiesOver yy) V I I' → IsMatchedUpToPowers yy.A (SeminormPointLiesOver yy) V J J' →
    ∀ ζ P, SeminormPointLiesOver yy ζ P → (∀ R ∈ normalizedBlowup V I, IsCenter P R → IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R) →
    (IsConstOnUnitBall F (normalizedBlowup V I) V J P ↔ yy.A.IsDominatedAt I' J' ζ)) ∧
  ∀ (J : IdealSheaf Λ KV) (J' : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf kb yy.A.K), IsMonomialRadiusStable F om V Tv V J → yy.A.IsStable J' →
    IsMatchedUpToPowers yy.A (SeminormPointLiesOver yy) V J J' → ∀ ζ P, SeminormPointLiesOver yy ζ P → (IsConstOnUnitBall F V V J P ↔ yy.A.IsDominatedAt yy.A.oneIdeal J' ζ)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
