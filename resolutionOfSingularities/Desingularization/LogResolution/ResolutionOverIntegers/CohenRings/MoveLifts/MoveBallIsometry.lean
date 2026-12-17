import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.LocalExpansionAlongBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.LogLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MoveLiftExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ClosedBallNearness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.FormalExpansionChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase)

universe u

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] [Algebra K K']
  [IsScalarTower Λ K K']
variable (p : ℕ) [Fact p.Prime] {m : ℕ} {t : Fin m → Λ}

def TubePointsHaveLifts (F₀ : InvertibleBoundaryVariety Λ K 0 p t) {l : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K') (V : PointSpace Λ K') {O : Type u} [CommRing O]
    [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) : Prop :=
  ∀ P ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube (V := Vp) (t := t) X'.F V, ∃ R ∈ V, IsCenter P R ∧ (1 : K') ∉ pullback X'.F.X X'.F.π R ∧
    ∀ c : ZariskiChart p (pullback X'.F.X X'.F.π) V, R ∈ spec c.A →
      ∃ (j : c.S →+* WittVector p O) (τ : Fin c.n → O), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id Λ K') P j τ ∧
        (Vp.v (∏ i, τ i ^ c.C.α i) : ℝ) = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V (pullback X'.F.X X'.F.π) P

def BallHasNearbyLift (F₀ : InvertibleBoundaryVariety Λ K 0 p t) {l : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K') (V : PointSpace Λ K') {O : Type u} [CommRing O]
    [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) : Prop :=
  ∀ (c : ZariskiChart p (pullback X'.F.X X'.F.π) V) (P Q : UntiltPoint Vp Λ K' t) (j : c.S →+* WittVector p O) (τ : Fin c.n → O)
    (r : ℝ≥0) (strict : Bool), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id Λ K') P j τ → r ≤ 1 → (strict = false → r < 1) →
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InBall (p := p) (π := pullback X'.F.X X'.F.π) (U := V) (AlgHom.id Λ K') P Q r strict →
    ∃ (j' : c.S →+* WittVector p O) (τ' : Fin c.n → O), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id Λ K') Q j' τ' ∧ IsNear Vp c.C j j' ∧
      (if strict then chartDistance Vp c.C j j' < r else chartDistance Vp c.C j j' ≤ r)

def NearLiftIsTubePoint (F₀ : InvertibleBoundaryVariety Λ K 0 p t) {l : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K') (V : PointSpace Λ K') {O : Type u} [CommRing O]
    [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) : Prop :=
  ∀ (c : ZariskiChart p (pullback X'.F.X X'.F.π) V) (P₀ : UntiltPoint Vp Λ K' t) (j₀ j : c.S →+* WittVector p O) (τ₀ τ : Fin c.n → O),
    P₀ ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube X'.F V → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id Λ K') P₀ j₀ τ₀ → IsLift Vp c.C j τ → IsDistinguished Vp (j (c.C.definingEquation p)) →
    IsNear Vp c.C j₀ j → chartDistance Vp c.C j₀ j < 1 →
    ∃ P : UntiltPoint Vp Λ K' t, P ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube X'.F V ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift c (AlgHom.id Λ K') P j τ

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
