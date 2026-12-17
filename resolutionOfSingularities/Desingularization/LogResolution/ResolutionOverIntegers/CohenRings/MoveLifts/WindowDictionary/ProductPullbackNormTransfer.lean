import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.ProductPullbackAndLiftIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

universe u

def ProductPullbackNormAndSncPrincipal : Prop := ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ)
  (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j) (eqv : PointSpace Λ KV → Prop)
  (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ om,
  ∀ (Ib Jb : IdealSheaf kb yy.tiltData.Kb), IsCoherentIdeal yy.tiltData.T.Fb.X Ib → IsCosupportedIn yy.tiltData.T.Fb.X Ib (pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π) →
    IsCoherentIdeal yy.tiltData.T.Fb.X Jb → IsCosupportedIn yy.tiltData.T.Fb.X Jb (pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π) →
  ∀ (ζ : yy.A.Point) (z : TubeTiltPoint Vp yy.A) (τ : TiltPoint Vp kb yy.tiltData.Kb), ζ ∈ yy.A.F.tube yy.A.space → LiesOverSeminormPoint z.1 ζ →
    TiltPointRestriction.IsRestriction yy.ib z.1 τ →
    (∀ wb : LocalSeminorm kb yy.tiltData.Kb, τ.LiesOver wb → yy.A.idealNorm (prodPullbackIdeal yy Ib) ζ = idealNorm yy.tiltData.T.Fb.X Ib wb) ∧
    ((∃ Rb, IsCenterOfTiltPointIn (normalizedBlowup yy.tiltData.T.Fb.X Ib) τ Rb ∧ IsSncAt (pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π) Rb ∧
        IsPrincipalAt (pullback yy.tiltData.T.Fb.X Jb) Rb) ↔
      ∃ R', Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.IsCenterOnBlowup yy.A.F (prodPullbackIdeal yy Ib) ζ R' ∧ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsSimpleNormalCrossingsAt yy.A.boundaryIdeal R' ∧
        Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsPrincipalAt (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.pullback yy.A.space (prodPullbackIdeal yy Jb)) R')

def ProductPullbackUnitBallIffDominated : Prop := ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ)
  (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j) (eqv : PointSpace Λ KV → Prop)
  (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ om,
  ∀ (Ib Jb : IdealSheaf kb yy.tiltData.Kb), IsCoherentIdeal yy.tiltData.T.Fb.X Ib → IsCosupportedIn yy.tiltData.T.Fb.X Ib (pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π) →
    IsCoherentIdeal yy.tiltData.T.Fb.X Jb → IsCosupportedIn yy.tiltData.T.Fb.X Jb (pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π) →
  ∀ (ζ : yy.A.Point) (z : TubeTiltPoint Vp yy.A) (τ : TiltPoint Vp kb yy.tiltData.Kb), ζ ∈ yy.A.F.tube yy.A.space → LiesOverSeminormPoint z.1 ζ →
    TiltPointRestriction.IsRestriction yy.ib z.1 τ →
    ((∃ Rb, IsCenterOfTiltPointIn (normalizedBlowup yy.tiltData.T.Fb.X Ib) τ Rb ∧ IsSncAt (pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π) Rb) →
      ((∀ (τ' : TiltPoint Vp kb yy.tiltData.Kb) (w wb : LocalSeminorm kb yy.tiltData.Kb), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.InTiltUnitBall (V := Vp) (pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π)
          (normalizedBlowup yy.tiltData.T.Fb.X Ib) τ τ' → τ.LiesOver w → τ'.LiesOver wb →
          idealNorm yy.tiltData.T.Fb.X Jb wb = idealNorm yy.tiltData.T.Fb.X Jb w) ↔
        yy.A.IsDominatedAt (prodPullbackIdeal yy Ib) (prodPullbackIdeal yy Jb) ζ))

def ExistsTiltContractionOfStableIdeal : Prop := ∀ (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] (red : Λ →+* kb) {m : ℕ} (t : Fin m → Λ)
  (KV : Type u) [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F : EquivariantBoundaryVariety Λ KV j) (eqv : PointSpace Λ KV → Prop)
  (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (om : UntiltPointRel Vp Λ KV t),
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om → ∀ yy : TiltFrame Vp Λ kb red F V Tv r₀ om,
  ∀ I' : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IdealSheaf kb yy.A.K, yy.A.IsStable I' →
    ∃ (Ib : IdealSheaf kb yy.tiltData.Kb) (e : ℕ), 1 ≤ e ∧ IsCoherentIdeal yy.tiltData.T.Fb.X Ib ∧ yy.tiltData.T.Fb.G.IsHomogeneousIdeal yy.tiltData.T.Fb.X Ib ∧
      IsCosupportedIn yy.tiltData.T.Fb.X Ib (pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π) ∧
      (∀ (ζ : yy.A.Point) (z : TubeTiltPoint Vp yy.A) (τ : TiltPoint Vp kb yy.tiltData.Kb) (wb : LocalSeminorm kb yy.tiltData.Kb), ζ ∈ yy.A.F.tube yy.A.space →
        LiesOverSeminormPoint z.1 ζ → TiltPointRestriction.IsRestriction yy.ib z.1 τ → τ.LiesOver wb → yy.A.idealNorm I' ζ ^ e = idealNorm yy.tiltData.T.Fb.X Ib wb) ∧
      (∀ (P Q : UntiltPoint Vp Λ yy.tiltData.Kh t) (r : ℝ) (τ τ' : TiltPoint Vp kb yy.tiltData.Kb) (w w' : LocalSeminorm kb yy.tiltData.Kb),
        yy.tiltData.T.IsUniformizerNorm P r → yy.tiltData.T.InClosedBall P Q r → yy.tiltData.T.Corresponds P τ → yy.tiltData.T.Corresponds Q τ' →
        τ.LiesOver w → τ'.LiesOver w' → idealNorm yy.tiltData.T.Fb.X Ib w = idealNorm yy.tiltData.T.Fb.X Ib w') ∧
      (∀ (P : UntiltPoint Vp Λ KV t) (P₁ P₂ : UntiltPoint Vp Λ yy.tiltData.Kh t) (R : Subalgebra Λ yy.tiltData.Kh) (τ₁ τ₂ : TiltPoint Vp kb yy.tiltData.Kb)
          (w₁ w₂ : LocalSeminorm kb yy.tiltData.Kb), P ∈ boundaryPoints (Vp := Vp) (t := t) F V → UntiltPointRestriction.IsRestriction yy.tiltData.ι P₁ P → UntiltPointRestriction.IsRestriction yy.tiltData.ι P₂ P →
        R ∈ yy.tiltData.T.F.X → HasSameGeometricCenter P₁ P₂ R → yy.tiltData.T.Corresponds P₁ τ₁ → yy.tiltData.T.Corresponds P₂ τ₂ →
        τ₁.LiesOver w₁ → τ₂.LiesOver w₂ → idealNorm yy.tiltData.T.Fb.X Ib w₁ = idealNorm yy.tiltData.T.Fb.X Ib w₂)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
