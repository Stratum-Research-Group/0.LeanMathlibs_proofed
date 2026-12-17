import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartLiftBalls
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.EquivariantMoves
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.LocalExpansionAlongBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MovesAndReductions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.LocalTranslations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.LogLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.GradedLocalExpansionData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.ReductionModPMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.MovedPointLifts

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity NNReal

universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  {m : ℕ} {t : Fin m → k}

def BaseLiftOfChartLift (Vp : PerfectCompleteValuation p O) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) {l : ℕ} (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K')
    (V : PointSpace k K') : Prop :=
  ∀ (c : ZariskiChart p (pullback X'.F.X X'.F.π) V) (cB : ZariskiChart p F₀.π F₀.X) (B : BaseLogLift p cB.C l c.C),
    (∀ (a : cB.A) (sB : cB.S), Ideal.Quotient.mk _ sB = cB.fch.ι a →
      ∃ a' : c.A, (a' : K') = algebraMap K K' (a : K) ∧ c.fch.ι a' = Ideal.Quotient.mk _ (B.L.Φ sB)) →
    ∀ (Q : UntiltPoint Vp k K' t) (jQ : c.S →+* WittVector p O) (τ : Fin c.n → O), IsChartLift c (AlgHom.id k K') Q jQ τ →
    ∃ τB : Fin cB.n → O, IsChartLift cB (IsScalarTower.toAlgHom k K K') Q (jQ.comp B.L.Φ) τB ∧
      Vp.v (∏ i, τB i ^ cB.C.α i) = Vp.v (∏ i, τ i ^ c.C.α i)

def ExistsRestrictionLiftIff (Vp : PerfectCompleteValuation p O) (t : Fin m → k) (K K' : Type u) [Field K] [Algebra k K] [Field K']
    [Algebra k K'] [Algebra K K'] [IsScalarTower k K K'] : Prop :=
  ∀ Q : UntiltPoint Vp k K' t, ∃ Qr : UntiltPoint Vp k K t, ∀ (π : IdealSheaf k K) (U : PointSpace k K) (c : ZariskiChart p π U)
    (j : c.S →+* WittVector p O) (τ : Fin c.n → O),
    IsChartLift c (IsScalarTower.toAlgHom k K K') Q j τ ↔ IsChartLift c (AlgHom.id k K) Qr j τ

def BaseChartBallLiftNear (Vp : PerfectCompleteValuation p O) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) : Prop :=
  MonicPolynomialsHaveRoots Vp → ∀ (c : ZariskiChart p F₀.π F₀.X) (P Q : UntiltPoint Vp k K t) (j : c.S →+* WittVector p O) (τ : Fin c.n → O)
    (r : ℝ≥0) (strict : Bool), IsChartLift c (AlgHom.id k K) P j τ → r ≤ 1 → (strict = false → r < 1) →
    InBall (p := p) (π := F₀.π) (U := F₀.X) (AlgHom.id k K) P Q r strict →
    ∃ (j' : c.S →+* WittVector p O) (τ' : Fin c.n → O), IsChartLift c (AlgHom.id k K) Q j' τ' ∧
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear Vp c.C j j' ∧
      (if strict then Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp c.C j j' < r else Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp c.C j j' ≤ r)

def IdealNormEqOfSimilarToMove (Vp : PerfectCompleteValuation p O) : Prop :=
  MonicPolynomialsHaveRoots Vp → ∀ {n nB l : ℕ} {S SB : Type u} [CommRing S] [CommRing SB] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S)
    (CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB) (L : LogLift p CB C) (N : ℕ) (j jQ : S →+* WittVector p O) (τ τQ : Fin n → O)
    (β : Fin nB → O) (jb : SB →+* WittVector p O) (g g' : Fin l → WittVector p O), 1 ≤ N →
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp C j τ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp C jQ τQ → IsMoveLift Vp CB N (j.comp L.Φ) β jb →
    IsDistinguished Vp (jb (CB.definingEquation p)) → IsDistinguished Vp (jQ (C.definingEquation p)) →
    IsSimilar Vp CB N jb (jQ.comp L.Φ) g g' (Vp.v (∏ i, τ i ^ C.α i)) →
    Vp.v (∏ i, τQ i ^ C.α i) = Vp.v (∏ i, τ i ^ C.α i)

def IdealNormEqLiftMonomialNorm (Vp : PerfectCompleteValuation p O) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N : ℕ) {l : ℕ} (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K')
    (V : PointSpace k K') : Prop :=
  StandingHypotheses p F₀ X' V Vp N → ∀ (c : ZariskiChart p (pullback X'.F.X X'.F.π) V) (Q : UntiltPoint Vp k K' t)
    (j : c.S →+* WittVector p O) (τ : Fin c.n → O), Q ∈ untiltTube X'.F V → IsChartLift c (AlgHom.id k K') Q j τ →
    untiltIdealNorm X'.F.X X'.F.π Q = (Vp.v (∏ i, τ i ^ c.C.α i) : ℝ)

def TubeSubsetSpaceTube (Vp : PerfectCompleteValuation p O) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N : ℕ) {l : ℕ} (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K')
    (V : PointSpace k K') : Prop :=
  StandingHypotheses p F₀ X' V Vp N → ∀ Q : UntiltPoint Vp k K' t, Q ∈ untiltTube X'.F V → Q ∈ untiltTube X'.F X'.F.X

def MoveHasLiftOnChart (Vp : PerfectCompleteValuation p O) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N : ℕ) {l : ℕ} (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K')
    (V : PointSpace k K') : Prop :=
  MonicPolynomialsHaveRoots Vp → StandingHypotheses p F₀ X' V Vp N → ∀ (c : ZariskiChart p (pullback X'.F.X X'.F.π) V) (Q₁ Q₂ : UntiltPoint Vp k K' t)
    (j : c.S →+* WittVector p O) (τ : Fin c.n → O), Q₁ ∈ untiltTube X'.F V → Q₂ ∈ untiltTube X'.F V →
    IsChartLift c (AlgHom.id k K') Q₁ j τ → IsMove (some N) X' Q₁ Q₂ true →
    ∃ (j' : c.S →+* WittVector p O) (τ' : Fin c.n → O), IsChartLift c (AlgHom.id k K') Q₂ j' τ'
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  {m : ℕ} {t : Fin m → k}

structure MovedPointsData (Vp : PerfectCompleteValuation p O) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N : ℕ) {l : ℕ}
    (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K') (V : PointSpace k K') where
  r₁ : ℕ
  r₂ : ℕ
  R₁ : Subalgebra k K'
  R₂ : Subalgebra k K'
  D₁ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedLocalExpansionDataAt p F₀ N X' V Vp r₁ R₁
  D₂ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.GradedLocalExpansionDataAt p F₀ N X' V Vp r₂ R₂
  P : UntiltPoint Vp k K' t
  Q₁ : UntiltPoint Vp k K' t
  Q₂ : UntiltPoint Vp k K' t
  j₁ : D₁.c.S →+* WittVector p O
  jQ₁ : D₁.c.S →+* WittVector p O
  τ₁ : Fin D₁.c.n → O
  τQ₁ : Fin D₁.c.n → O
  j₂ : D₂.c.S →+* WittVector p O
  jQ₂ : D₂.c.S →+* WittVector p O
  τ₂ : Fin D₂.c.n → O
  τQ₂ : Fin D₂.c.n → O
  β₁ : Fin D₁.cB.n → O
  β₂ : Fin D₂.cB.n → O
  jb₁ : D₁.cB.S →+* WittVector p O
  jb₂ : D₂.cB.S →+* WittVector p O
  j'' : D₂.cB.S →+* WittVector p O
  Qb : UntiltPoint Vp k K t
  τb : Fin D₁.cB.n → O
  τ'' : Fin D₂.cB.n → O
  hP : P ∈ untiltTube X'.F V
  hQ₁ : Q₁ ∈ untiltTube X'.F V
  hQ₂ : Q₂ ∈ untiltTube X'.F V
  hj₁ : IsChartLift D₁.c (AlgHom.id k K') P j₁ τ₁
  hj₂ : IsChartLift D₂.c (AlgHom.id k K') P j₂ τ₂
  hjQ₁ : IsChartLift D₁.c (AlgHom.id k K') Q₁ jQ₁ τQ₁
  hjQ₂ : IsChartLift D₂.c (AlgHom.id k K') Q₂ jQ₂ τQ₂
  hm₁ : IsMoveLift Vp D₁.cB.C N (j₁.comp D₁.B.L.Φ) β₁ jb₁
  hm₂ : IsMoveLift Vp D₂.cB.C N (j₂.comp D₂.B.L.Φ) β₂ jb₂
  hd₁ : IsDistinguished Vp (jb₁ (D₁.cB.C.definingEquation p))
  hd₂ : IsDistinguished Vp (jb₂ (D₂.cB.C.definingEquation p))
  hs₁ : IsSimilar Vp D₁.cB.C N jb₁ (jQ₁.comp D₁.B.L.Φ) (fun a => j₁ (D₁.B.v a)) (fun a => jQ₁ (D₁.B.v a))
      (Vp.v (∏ i, τ₁ i ^ D₁.c.C.α i))
  hs₂ : IsSimilar Vp D₂.cB.C N jb₂ (jQ₂.comp D₂.B.L.Φ) (fun a => j₂ (D₂.B.v a)) (fun a => jQ₂ (D₂.B.v a))
      (Vp.v (∏ i, τ₂ i ^ D₂.c.C.α i))
  hb₁ : IsChartLift D₁.cB (AlgHom.id k K) Qb jb₁ τb
  hb₂ : IsChartLift D₂.cB (AlgHom.id k K) Qb j'' τ''
  hsc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear Vp D₂.cB.C jb₂ j''
  hdv : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp D₂.cB.C jb₂ j'' ≤ Vp.v (∏ i, τ₁ i ^ D₁.c.C.α i) ^ (N + 1)

def MovedPointsHypotheses (Vp : PerfectCompleteValuation p O) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N : ℕ) {l : ℕ} (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K')
    (V : PointSpace k K') : Prop :=
  1 ≤ N ∧ F₀.p = p ∧ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsBase F₀.toEquivariantBoundaryVariety (some N) ∧
    (∃ (κ : Type u) (_ : Field κ) (red : k →+* κ), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.ExistsWittBase p red t) ∧ MonicPolynomialsHaveRoots Vp ∧
    StandingHypotheses p F₀ X' V Vp N

def ExistsNearBaseLiftOfMovedPoint (Vp : PerfectCompleteValuation p O) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N : ℕ) {l : ℕ} (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K')
    (V : PointSpace k K') : Prop :=
  MovedPointsHypotheses Vp F₀ N X' V → ∀ q : MovedPointsData Vp F₀ N X' V,
    ∃ (jq : q.D₂.cB.S →+* WittVector p O) (τq : Fin q.D₂.cB.n → O),
      IsChartLift q.D₂.cB (IsScalarTower.toAlgHom k K K') q.Q₁ jq τq ∧
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear Vp q.D₂.cB.C jq (q.jQ₂.comp q.D₂.B.L.Φ) ∧
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp q.D₂.cB.C jq (q.jQ₂.comp q.D₂.B.L.Φ) ≤ Vp.v (∏ i, q.τ₁ i ^ q.D₁.c.C.α i) ^ (N + 1)

def VarTiltsDifferByOneUnit (Vp : PerfectCompleteValuation p O) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N : ℕ) {l : ℕ} (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K')
    (V : PointSpace k K') : Prop :=
  MovedPointsHypotheses Vp F₀ N X' V → ∀ q : MovedPointsData Vp F₀ N X' V, ∀ a : Fin l, ∃ (vb c : O),
    IsTiltAt q.Q₁ (X'.v a) vb ∧ IsTiltAt q.Q₂ (X'.v a) (vb * c) ∧ Vp.v (c - 1) < 1

def IsSimilarOfMovedLift (Vp : PerfectCompleteValuation p O) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N : ℕ) {l : ℕ} (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K')
    (V : PointSpace k K') : Prop :=
  MovedPointsHypotheses Vp F₀ N X' V → ∀ q : MovedPointsData Vp F₀ N X' V, ∀ (j' : q.D₁.c.S →+* WittVector p O) (τ' : Fin q.D₁.c.n → O),
    IsChartLift q.D₁.c (AlgHom.id k K') q.Q₂ j' τ' →
    IsSimilar Vp q.D₁.cB.C N (q.jQ₁.comp q.D₁.B.L.Φ) (j'.comp q.D₁.B.L.Φ) (fun a => q.jQ₁ (q.D₁.B.v a))
      (fun a => j' (q.D₁.B.v a)) (Vp.v (∏ i, q.τQ₁ i ^ q.D₁.c.C.α i))

def NearBaseOfMovedLift (Vp : PerfectCompleteValuation p O) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N : ℕ) {l : ℕ} (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K')
    (V : PointSpace k K') : Prop :=
  MovedPointsHypotheses Vp F₀ N X' V → ∀ q : MovedPointsData Vp F₀ N X' V, ∀ (j' : q.D₁.c.S →+* WittVector p O) (τ' : Fin q.D₁.c.n → O),
    IsChartLift q.D₁.c (AlgHom.id k K') q.Q₂ j' τ' →
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear Vp q.D₁.cB.C (q.jQ₁.comp q.D₁.B.L.Φ) (j'.comp q.D₁.B.L.Φ) ∧
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp q.D₁.cB.C (q.jQ₁.comp q.D₁.B.L.Φ) (j'.comp q.D₁.B.L.Φ) ≤
        Vp.v (∏ i, q.τQ₁ i ^ q.D₁.c.C.α i) ^ (N + 1)

def VarNormCloseOfMovedLift (Vp : PerfectCompleteValuation p O) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (N : ℕ) {l : ℕ} (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K')
    (V : PointSpace k K') : Prop :=
  MovedPointsHypotheses Vp F₀ N X' V → ∀ q : MovedPointsData Vp F₀ N X' V, ∀ (j' : q.D₁.c.S →+* WittVector p O) (τ' : Fin q.D₁.c.n → O),
    IsChartLift q.D₁.c (AlgHom.id k K') q.Q₂ j' τ' → ∀ a : Fin l,
    untiltNorm Vp (j' (q.D₁.B.L.Φ (q.D₁.cB.C.definingEquation p))) (j' (q.D₁.B.v a) - q.jQ₁ (q.D₁.B.v a)) ≤
      Vp.v (∏ i, q.τQ₁ i ^ q.D₁.c.C.α i) * untiltNorm Vp (j' (q.D₁.B.L.Φ (q.D₁.cB.C.definingEquation p))) (q.jQ₁ (q.D₁.B.v a))
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.MovedPointLifts
