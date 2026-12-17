import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TorusTranslates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GradedChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.GradedDoubleChart
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence
  Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltField UntiltRing)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def ExistsTorusCoaction : Prop :=
  ∀ (k K : Type u) [CommRing k] [Field K] [Algebra k K] (l r : ℕ) (G : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusGrading k K (l + r)),
    ∃ c : K →ₐ[k] FractionRing (MvPolynomial (Fin r) K), ∀ (w : Fin (l + r) → ℤ) (f : K), f ∈ G.pc w →
      c f = algebraMap K _ f * ∏ m, (algebraMap (MvPolynomial (Fin r) K) _ (MvPolynomial.X m)) ^ (w (Fin.natAdd l m))

def TorusCoactionFixesEmbeddedField : Prop :=
  ∀ (k KV K : Type u) [CommRing k] [Field KV] [Algebra k KV] [Field K] [Algebra k K] (l r : ℕ)
    (GV : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusGrading k KV l) (G : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusGrading k K (l + r)) (ι : KV →ₐ[k] K)
    (c : K →ₐ[k] FractionRing (MvPolynomial (Fin r) K)),
    (∀ (lw : Fin l → ℤ) (x : KV), x ∈ GV.pc lw → ι x ∈ G.pc (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.extendWeight l r lw)) →
    (∀ (w : Fin (l + r) → ℤ) (f : K), f ∈ G.pc w →
      c f = algebraMap K _ f * ∏ m, (algebraMap (MvPolynomial (Fin r) K) _ (MvPolynomial.X m)) ^ (w (Fin.natAdd l m))) →
    ∀ x : KV, c (ι x) = algebraMap K _ (ι x)

def ExistsTwistedUntiltPoint (Vp : PerfectCompleteValuation p O) : Prop :=
  ∀ (k K : Type u) [CommRing k] [Field K] [Algebra k K] {mt : ℕ} (t : Fin mt → k) (r : ℕ)
    (c : K →ₐ[k] FractionRing (MvPolynomial (Fin r) K)) (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp k K t) (e : Fin r → (UntiltField Vp P.ξ)ˣ),
    ∃ (P'' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp k K t) (h : P''.ξ = P.ξ),
      (∀ x : K, c x = algebraMap K _ x → ((x ∈ P''.R ↔ x ∈ P.R) ∧
        ∀ (hx : x ∈ P''.R) (hx' : x ∈ P.R), cast (congrArg (UntiltField Vp) h) (P''.η ⟨x, hx⟩) = P.η ⟨x, hx'⟩)) ∧
      ∀ (x : K) (v : Fin r → ℤ) (hx : x ∈ P.R),
        c x = algebraMap K _ x * ∏ m, (algebraMap (MvPolynomial (Fin r) K) _ (MvPolynomial.X m)) ^ (v m) →
        ∃ hx'' : x ∈ P''.R, cast (congrArg (UntiltField Vp) h) (P''.η ⟨x, hx''⟩) =
          P.η ⟨x, hx⟩ * ((∏ m, e m ^ v m : (UntiltField Vp P.ξ)ˣ) : UntiltField Vp P.ξ)

def ExistsTiltPointRestriction (Vp : PerfectCompleteValuation p O) : Prop :=
  ∀ (kb Kb K : Type u) [Field kb] [Field Kb] [Algebra kb Kb] [Field K] [Algebra kb K] (ib : Kb →ₐ[kb] K)
    (ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K), ∃ τP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb Kb, TiltPointRestriction.IsRestriction ib ζ τP

def TwistedPointIsChartLift (Vp : PerfectCompleteValuation p O) : Prop :=
  ∀ (Λ K kb Kb : Type u) [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb] {mt : ℕ}
    (t : Fin mt → Λ) (n : ℕ) (G : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.TorusGrading Λ K n) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb)
    (𝒢 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GradedChart (p := p) D.C n), G.IsHomogeneous D.R →
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsGradedChartMap 𝒢 G D.R (D.C.definingEquation p) D.ι →
    ∀ (P P'' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ K t) (j jc : D.S →+* WittVector p O) (gg : Fin n → Oˣ), D.IsChartLift Vp P j →
    (∀ u s, s ∈ 𝒢.𝒜 u → jc s = ((∏ k, (Units.map (WittVector.teichmuller p : O →* WittVector p O) (gg k)) ^ u k :
      (WittVector p O)ˣ) : WittVector p O) * j s) →
    (∃ h : P''.ξ = P.ξ, ∀ u (x : K) (hx : x ∈ P.R), x ∈ G.pc u → ∃ hx'' : x ∈ P''.R,
      cast (congrArg (UntiltField Vp) h) (P''.η ⟨x, hx''⟩) = algebraMap (UntiltRing Vp P.ξ) (UntiltField Vp P.ξ)
        (Ideal.Quotient.mk _ ((∏ k, (Units.map (WittVector.teichmuller p : O →* WittVector p O) (gg k)) ^ u k :
          (WittVector p O)ˣ) : WittVector p O)) *
          P.η ⟨x, hx⟩) →
    D.IsChartLift Vp P'' jc

def ExistsCorrespondenceOnDoubleChart (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [CharP kb p] : Prop :=
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [FaithfulSMul Λ K₀] [Field KV]
    [Algebra Λ KV] [FaithfulSMul Λ KV] [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {l : ℕ} (FV : EquivariantBoundaryVariety Λ KV l)
    (TD : TiltProductData Vp Λ kb red KV t l FV) (ek : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.IsSurjectiveReductionWithKernel p red t) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t) (N : ℕ)
    (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV) (V : PointSpace Λ KV) (r₀ : ℕ) (KY : Type u) [Field KY] [Algebra kb KY]
    (Y : LinkedChartProductData TD ek F₀ N X' V r₀ KY), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltStandingHypotheses Vp red X'.F FV V ek →
    ∀ (a : Fin Y.m) (ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TubePoint Y) (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ KV t), (∀ x : Y.A a, ∃ c : O, HasValue Vp ζ.1 x c) →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.LiesOver TD.T.toCompletionTiltPair TD.ι Y.ib ζ.1 P →
      ∃ (P' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ TD.Kh t) (τP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb TD.Kb), UntiltPointRestriction.IsRestriction TD.ι P' P ∧
        TiltPointRestriction.IsRestriction Y.ib ζ.1 τP ∧ (Y.L a).doubleChart.D.Corresponds Vp P' τP

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts
