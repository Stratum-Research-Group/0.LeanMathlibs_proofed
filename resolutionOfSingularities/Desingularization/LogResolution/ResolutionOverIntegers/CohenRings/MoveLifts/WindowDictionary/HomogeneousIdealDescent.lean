import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.CoherentIdealsOfBalls
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (IsZariskiLocallyProduct HasGenericFibers HomogeneousClosureOfNormBounds boundaryTube IsSurjectiveOnLocalRings)

universe u

namespace ExistsDescentOfBallConstTiltIdeal

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] {m : ℕ} {t : Fin m → Λ} {red : Λ →+* kb}
  {KV : Type u} [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} {F : EquivariantBoundaryVariety Λ KV j}
  {V : PointSpace Λ KV} {Tv : IdealSheaf Λ KV} {r₀ : ℕ} {om : UntiltPointRel Vp Λ KV t}

def UniformizerNormPowLeIdealNorm (eqv : PointSpace Λ KV → Prop) (yy : TiltFrame Vp Λ kb red F V Tv r₀ om) : Prop :=
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om →
  ∀ Ib : IdealSheaf kb yy.tiltData.Kb, IsCoherentIdeal yy.tiltData.T.Fb.X Ib → IsCosupportedIn yy.tiltData.T.Fb.X Ib (pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π) →
    ∃ M : ℕ, ∀ (P : UntiltPoint Vp Λ yy.tiltData.Kh t) (r : ℝ) (τ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb yy.tiltData.Kb) (wb : LocalSeminorm kb yy.tiltData.Kb),
      yy.tiltData.T.IsUniformizerNorm P r → yy.tiltData.T.Corresponds P τ → τ.LiesOver wb → r ^ M ≤ idealNorm yy.tiltData.T.Fb.X Ib wb

def ExistsHomogeneousIdealOfNormEqPow (eqv : PointSpace Λ KV → Prop) (yy : TiltFrame Vp Λ kb red F V Tv r₀ om) : Prop :=
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om →
  ∀ Ib : IdealSheaf kb yy.tiltData.Kb, IsCoherentIdeal yy.tiltData.T.Fb.X Ib → yy.tiltData.T.Fb.G.IsHomogeneousIdeal yy.tiltData.T.Fb.X Ib →
    IsCosupportedIn yy.tiltData.T.Fb.X Ib (pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π) →
  ∀ (J : IdealSheaf Λ yy.tiltData.Kh) (d : ℕ), 0 < d → IsCoherentIdeal yy.tiltData.T.F.X J → IsCosupportedIn yy.tiltData.T.F.X J (pullback yy.tiltData.T.F.X yy.tiltData.T.F.π) →
    (∀ (P : UntiltPoint Vp Λ yy.tiltData.Kh t) (τ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb yy.tiltData.Kb) (w : LocalSeminorm Λ yy.tiltData.Kh) (wb : LocalSeminorm kb yy.tiltData.Kb),
      yy.tiltData.T.Corresponds P τ → P.LiesOver w → τ.LiesOver wb → w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube yy.tiltData.T.F yy.tiltData.T.F.X →
      idealNorm yy.tiltData.T.F.X J w = idealNorm yy.tiltData.T.Fb.X Ib wb ^ d) →
    ∃ J' : IdealSheaf Λ yy.tiltData.Kh, IsCoherentIdeal yy.tiltData.T.F.X J' ∧ yy.tiltData.T.F.G.IsHomogeneousIdeal yy.tiltData.T.F.X J' ∧
      IsCosupportedIn yy.tiltData.T.F.X J' (pullback yy.tiltData.T.F.X yy.tiltData.T.F.π) ∧
      ∀ (P : UntiltPoint Vp Λ yy.tiltData.Kh t) (τ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb yy.tiltData.Kb) (wb : LocalSeminorm kb yy.tiltData.Kb),
        yy.tiltData.T.Corresponds P τ → τ.LiesOver wb → untiltIdealNorm yy.tiltData.T.F.X J' P = idealNorm yy.tiltData.T.Fb.X Ib wb ^ d

def HomogeneousIdealDescendsAlongProjection (eqv : PointSpace Λ KV → Prop) (yy : TiltFrame Vp Λ kb red F V Tv r₀ om) : Prop :=
  TiltStandingHypotheses Vp red F eqv V Tv r₀ om om →
  ∀ J' : IdealSheaf Λ yy.tiltData.Kh, IsCoherentIdeal yy.tiltData.T.F.X J' → yy.tiltData.T.F.G.IsHomogeneousIdeal yy.tiltData.T.F.X J' →
    IsCosupportedIn yy.tiltData.T.F.X J' (pullback yy.tiltData.T.F.X yy.tiltData.T.F.π) →
    (∀ (P : UntiltPoint Vp Λ KV t) (P₁ P₂ : UntiltPoint Vp Λ yy.tiltData.Kh t) (R : Subalgebra Λ yy.tiltData.Kh) (τ₁ τ₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb yy.tiltData.Kb),
      P ∈ boundaryPoints (Vp := Vp) (t := t) F V → UntiltPointRestriction.IsRestriction yy.tiltData.ι P₁ P → UntiltPointRestriction.IsRestriction yy.tiltData.ι P₂ P → R ∈ yy.tiltData.T.F.X →
      HasSameGeometricCenter P₁ P₂ R → yy.tiltData.T.Corresponds P₁ τ₁ → yy.tiltData.T.Corresponds P₂ τ₂ →
      untiltIdealNorm yy.tiltData.T.F.X J' P₁ = untiltIdealNorm yy.tiltData.T.F.X J' P₂) →
    ∃ J₀ : IdealSheaf Λ KV, IsCoherentIdeal V J₀ ∧ F.G.IsHomogeneousIdeal V J₀ ∧ IsCosupportedIn V J₀ (pullback F.X F.π) ∧
      ∀ (P : UntiltPoint Vp Λ KV t) (P' : UntiltPoint Vp Λ yy.tiltData.Kh t) (τ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb yy.tiltData.Kb), P ∈ boundaryPoints (Vp := Vp) (t := t) F V →
        UntiltPointRestriction.IsRestriction yy.tiltData.ι P' P → yy.tiltData.T.Corresponds P' τ → untiltIdealNorm V J₀ P = untiltIdealNorm yy.tiltData.T.F.X J' P'

theorem exists_invariantIdeal_idealNorm_eq_pow_of_tiltFrame {eqv : PointSpace Λ KV → Prop} 
    (hT : ∀ {e : ℕ} {s : Fin e → Λ} {φ : Λ →+* Λ} (hW : FrobeniusLiftBase Λ p kb red s t φ), NormFunctionTransfer Vp Λ kb hW)
    (hstd : TiltStandingHypotheses Vp red F eqv V Tv r₀ om om) (yy : TiltFrame Vp Λ kb red F V Tv r₀ om)
    (hPi : UniformizerNormPowLeIdealNorm eqv yy) (hInv : ExistsHomogeneousIdealOfNormEqPow eqv yy) (hDesc : HomogeneousIdealDescendsAlongProjection eqv yy) :
  ∀ Ib : IdealSheaf kb yy.tiltData.Kb, IsCoherentIdeal yy.tiltData.T.Fb.X Ib → yy.tiltData.T.Fb.G.IsHomogeneousIdeal yy.tiltData.T.Fb.X Ib →
    IsCosupportedIn yy.tiltData.T.Fb.X Ib (pullback yy.tiltData.T.Fb.X yy.tiltData.T.Fb.π) →
    (∀ (P Q : UntiltPoint Vp Λ yy.tiltData.Kh t) (r : ℝ) (τ τ' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb yy.tiltData.Kb) (w w' : LocalSeminorm kb yy.tiltData.Kb),
        yy.tiltData.T.IsUniformizerNorm P r → yy.tiltData.T.InClosedBall P Q r → yy.tiltData.T.Corresponds P τ → yy.tiltData.T.Corresponds Q τ' →
        τ.LiesOver w → τ'.LiesOver w' → idealNorm yy.tiltData.T.Fb.X Ib w = idealNorm yy.tiltData.T.Fb.X Ib w') →
    (∀ (P : UntiltPoint Vp Λ KV t) (P₁ P₂ : UntiltPoint Vp Λ yy.tiltData.Kh t) (R : Subalgebra Λ yy.tiltData.Kh) (τ₁ τ₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb yy.tiltData.Kb)
          (w₁ w₂ : LocalSeminorm kb yy.tiltData.Kb), P ∈ boundaryPoints (Vp := Vp) (t := t) F V → UntiltPointRestriction.IsRestriction yy.tiltData.ι P₁ P → UntiltPointRestriction.IsRestriction yy.tiltData.ι P₂ P →
        R ∈ yy.tiltData.T.F.X → HasSameGeometricCenter P₁ P₂ R → yy.tiltData.T.Corresponds P₁ τ₁ → yy.tiltData.T.Corresponds P₂ τ₂ →
        τ₁.LiesOver w₁ → τ₂.LiesOver w₂ → idealNorm yy.tiltData.T.Fb.X Ib w₁ = idealNorm yy.tiltData.T.Fb.X Ib w₂) →
    ∃ (I : IdealSheaf Λ KV) (D : ℕ), 1 ≤ D ∧ IsCoherentIdeal V I ∧ F.G.IsHomogeneousIdeal V I ∧ IsCosupportedIn V I (pullback F.X F.π) ∧
      ∀ (P : UntiltPoint Vp Λ KV t) (P' : UntiltPoint Vp Λ yy.tiltData.Kh t) (τ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb yy.tiltData.Kb) (wb : LocalSeminorm kb yy.tiltData.Kb),
        P ∈ boundaryPoints (Vp := Vp) (t := t) F V → UntiltPointRestriction.IsRestriction yy.tiltData.ι P' P → yy.tiltData.T.Corresponds P' τ → τ.LiesOver wb →
        untiltIdealNorm V I P = idealNorm yy.tiltData.T.Fb.X Ib wb ^ D := by
  intro Ib hIi hIinv hIc hBall hFib
  obtain ⟨⟨e₀, s₀, φ₀, hW⟩, hsc, -, hFp, hF1, -, hAC, ⟨hmod, -⟩, -⟩ := id hstd
  have : FaithfulSMul kb yy.tiltData.Kb :=
    (faithfulSMul_iff_algebraMap_injective kb yy.tiltData.Kb).2 (algebraMap kb yy.tiltData.Kb).injective
  obtain ⟨d, J, hd, hJi, hJc, hJ⟩ :=
    exists_coherentIdeal_idealNorm_eq_pow_of_ball yy.tiltData.T.toSelf (hT hW) hAC Ib hIi hIc (hPi hstd Ib hIi hIc) hBall
  obtain ⟨J', hJ'i, hJ'inv, hJ'c, hJ'⟩ := hInv hstd Ib hIi hIinv hIc J d hd hJi hJc hJ
  obtain ⟨J₀, h0i, h0inv, h0c, h0⟩ := hDesc hstd J' hJ'i hJ'inv hJ'c
    (fun P P₁ P₂ R τ₁ τ₂ hP h1 h2 hR hS hc1 hc2 => by
      obtain ⟨w₁, hw₁⟩ := exists_liesOver_of_corresponds yy.tiltData.T hc1
      obtain ⟨w₂, hw₂⟩ := exists_liesOver_of_corresponds yy.tiltData.T hc2
      rw [hJ' P₁ τ₁ w₁ hc1 hw₁, hJ' P₂ τ₂ w₂ hc2 hw₂,
        hFib P P₁ P₂ R τ₁ τ₂ w₁ w₂ hP h1 h2 hR hS hc1 hc2 hw₁ hw₂])
  refine ⟨J₀, d, hd, h0i, h0inv, h0c, fun P P' τ wb hP hR hc hwb => ?_⟩
  rw [h0 P P' τ hP hR hc, hJ' P' τ wb hc hwb]

end

end ExistsDescentOfBallConstTiltIdeal

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
