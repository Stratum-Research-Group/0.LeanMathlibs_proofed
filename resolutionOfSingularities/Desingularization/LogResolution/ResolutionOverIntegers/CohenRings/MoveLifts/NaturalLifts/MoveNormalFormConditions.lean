import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MoveBallIsometry
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.GradedLocalExpansionData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.EquivariantMoves
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableBlowupWindow
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase)

universe u

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] [Algebra K K']
  [IsScalarTower Λ K K']
variable (p : ℕ) [Fact p.Prime] {m : ℕ} {t : Fin m → Λ}

def MoveOfGradedChartSimilarity (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {l : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K') (V : PointSpace Λ K') {O : Type u}
    [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) : Prop :=
  ∀ (r' : ℕ) (R : Subalgebra Λ K') (D : GradedLocalExpansionDataAt p F₀ N X' V Vp r' R) (P' Q'' : UntiltPoint Vp Λ K' t)
    (jP' jQ : D.c.S →+* WittVector p O) (τP' τQ : Fin D.c.n → O) (β : Fin D.cB.n → O) (jβ : D.cB.S →+* WittVector p O),
    P' ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube X'.F V → Q'' ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube X'.F V → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift D.c (AlgHom.id Λ K') P' jP' τP' →
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift D.c (AlgHom.id Λ K') Q'' jQ τQ → (∀ b, Vp.v (β b) < 1) →
    IsMoveLift Vp D.cB.C N (jQ.comp D.B.L.Φ) β jβ → IsDistinguished Vp (jβ (D.cB.C.definingEquation p)) →
    IsSimilar Vp D.cB.C N jβ (jP'.comp D.B.L.Φ) (fun a => jQ (D.B.v a)) (fun a => jP' (D.B.v a))
      (Vp.v (∏ i, τQ i ^ D.c.C.α i)) →
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsMove (some N) X' P' Q'' true
end

section
variable (Λ : Type u) [CommRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] {m : ℕ} {t : Fin m → Λ}

abbrev StandardPointConstructionHyp (K K' : Type u) [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] [Algebra K K'] [IsScalarTower Λ K K']
    (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {l : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K') (V : PointSpace Λ K')
    (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) : Prop :=
  1 ≤ N ∧ MonicPolynomialsHaveRoots Vp ∧ StandingHypotheses p F₀ X' V Vp N ∧ IsBase F₀.toEquivariantBoundaryVariety (some N) ∧ BoundedSeminormsArePullbacks Vp κ ∧ UntiltFieldIsValued Vp
end

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def TubePointsLiftUnderPointHyp : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
  [Algebra K K'] [IsScalarTower Λ K K'] (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {l : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K')
  (V : PointSpace Λ K') (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O),
  StandardPointConstructionHyp Λ p κ K K' F₀ N X' V O Vp → TubePointsHaveLifts p F₀ X' V Vp

def BallReadOfResidueStandingHyp : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
  [Algebra K K'] [IsScalarTower Λ K K'] (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {l : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K')
  (V : PointSpace Λ K') (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O),
  StandardPointConstructionHyp Λ p κ K K' F₀ N X' V O Vp → BallHasNearbyLift p F₀ X' V Vp

def UntiltPointsInTubeUnderPointHyp : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
  [Algebra K K'] [IsScalarTower Λ K K'] (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {l : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K')
  (V : PointSpace Λ K') (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O),
  StandardPointConstructionHyp Λ p κ K K' F₀ N X' V O Vp → NearLiftIsTubePoint p F₀ X' V Vp

def MoveOfGradedChartSimilarityUnderPointHyp : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
  [Algebra K K'] [IsScalarTower Λ K K'] (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {l : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K')
  (V : PointSpace Λ K') (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O),
  StandardPointConstructionHyp Λ p κ K K' F₀ N X' V O Vp → MoveOfGradedChartSimilarity p F₀ N X' V Vp

def ExistsTubePointWithSameIdealNorms : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
  [Algebra K K'] [IsScalarTower Λ K K'] (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {l : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K')
  (V : PointSpace Λ K'), 1 ≤ N →
  ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O),
  HasLocalExpansionDataOnBoundary p F₀ N X' V Vp → MonicPolynomialsHaveRoots Vp → StandingHypotheses p F₀ X' V Vp N →
  ∀ (P Q' : UntiltPoint Vp Λ K' t) (r : ℝ≥0), P ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube X'.F V → r < 1 →
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InBall (p := p) (π := pullback X'.F.X X'.F.π) (U := V) (AlgHom.id Λ K') P Q' r false → ∃ Q'' : UntiltPoint Vp Λ K' t, Q'' ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube X'.F V ∧
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InBall (p := p) (π := pullback X'.F.X X'.F.π) (U := V) (AlgHom.id Λ K') P Q'' r false ∧
      ∀ J : IdealSheaf Λ K', (∀ R ∈ V, J R ⊆ (R : Set K')) → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V J Q'' = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V J Q'

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
