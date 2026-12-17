import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.MoveNormalFormConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.GradedExpansionOfWindow
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase)
universe u
section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] [Algebra K K']
  [IsScalarTower Λ K K']
variable (p : ℕ) [Fact p.Prime] {m : ℕ} {t : Fin m → Λ}
structure LocalExpansionDataOnChartAt (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {l : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K') (V : PointSpace Λ K') {O : Type u}
    [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) (r' : ℕ) (R : Subalgebra Λ K')
    extends GradedChartAtPoint p F₀ X' V R where
  mono : IsMonomialBaseLift B
  τL : LocalTranslation p c.C r' cB.n
  t0 : IdentityOnZeroSection τL
  expansion_fixes_base : FixesTorsorCoords B τL
  tinv : ExistsNegInvolution τL
  add : AdditivityRing τL
  pt : MoveIsPointWithReduction Vp B N τL
  rigid : IsRigidAt Vp B N
def HasChartLocalExpansionDataOnBoundary (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {l : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K') (V : PointSpace Λ K') {O : Type u}
    [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) : Prop :=
  ∀ R ∈ V, (1 : K') ∉ pullback X'.F.X X'.F.π R → ∃ r', Nonempty (LocalExpansionDataOnChartAt p F₀ N X' V Vp r' R)
def MoveNormalFormOnChartData (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {l : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K') (V : PointSpace Λ K') {O : Type u}
    [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) : Prop :=
  ∀ (r' : ℕ) (R : Subalgebra Λ K') (D : LocalExpansionDataOnChartAt p F₀ N X' V Vp r' R) (P Q : UntiltPoint Vp Λ K' t)
    (jP : D.c.S →+* WittVector p O) (τP : Fin D.c.n → O), P ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube X'.F V →
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift D.c (AlgHom.id Λ K') P jP τP → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsMove (some N) X' P Q true →
    ∃ β : Fin D.cB.n → O, (∀ b, Vp.v (β b) < 1) ∧ ∃ (Q₀ : UntiltPoint Vp Λ K' t) (jQ₀ : D.c.S →+* WittVector p O)
      (τQ₀ : Fin D.c.n → O), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift D.c (AlgHom.id Λ K') Q₀ jQ₀ τQ₀ ∧
      (∀ (jβ : D.cB.S →+* WittVector p O) (jQ₁ : D.c.S →+* WittVector p O) (τQ₁ : Fin D.c.n → O),
        IsMoveLift Vp D.cB.C N (jP.comp D.B.L.Φ) β jβ → IsDistinguished Vp (jβ (D.cB.C.definingEquation p)) → IsLift Vp D.c.C jQ₁ τQ₁ →
        IsSimilar Vp D.cB.C N jβ (jQ₁.comp D.B.L.Φ) (fun a => jP (D.B.v a)) (fun a => jQ₁ (D.B.v a))
          (Vp.v (∏ i, τP i ^ D.c.C.α i)) →
        IsNear Vp D.c.C jQ₀ jQ₁ ∧ chartDistance Vp D.c.C jQ₀ jQ₁ ≤ Vp.v (∏ i, τP i ^ D.c.C.α i)) ∧
      ∀ (Q' : UntiltPoint Vp Λ K' t) (r : ℝ≥0) (strict : Bool), r ≤ 1 → (strict = false → r < 1) → Q' ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube X'.F V →
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InBall (p := p) (π := pullback X'.F.X X'.F.π) (U := V) (AlgHom.id Λ K') Q Q' r strict →
        ∃ Q₀' : UntiltPoint Vp Λ K' t, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InBall (p := p) (π := pullback X'.F.X X'.F.π) (U := V) (AlgHom.id Λ K') Q₀ Q₀' r strict ∧
          Q₀' ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube X'.F V ∧ ∀ P' : UntiltPoint Vp Λ K' t, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsMove (some N) X' P' Q₀' true → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsMove (some N) X' P' Q' true

def MoveOfChartSimilarity (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {l : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K') (V : PointSpace Λ K') {O : Type u}
    [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O) : Prop :=
  ∀ (r' : ℕ) (R : Subalgebra Λ K') (D : LocalExpansionDataOnChartAt p F₀ N X' V Vp r' R) (P' Q'' : UntiltPoint Vp Λ K' t)
    (jP' jQ : D.c.S →+* WittVector p O) (τP' τQ : Fin D.c.n → O) (β : Fin D.cB.n → O) (jβ : D.cB.S →+* WittVector p O),
    P' ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube X'.F V → Q'' ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube X'.F V → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift D.c (AlgHom.id Λ K') P' jP' τP' →
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift D.c (AlgHom.id Λ K') Q'' jQ τQ → (∀ b, Vp.v (β b) < 1) →
    IsMoveLift Vp D.cB.C N (jQ.comp D.B.L.Φ) β jβ → IsDistinguished Vp (jβ (D.cB.C.definingEquation p)) →
    IsSimilar Vp D.cB.C N jβ (jP'.comp D.B.L.Φ) (fun a => jQ (D.B.v a)) (fun a => jP' (D.B.v a))
      (Vp.v (∏ i, τQ i ^ D.c.C.α i)) →
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsMove (some N) X' P' Q'' true
end
section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)
def MoveNormalFormOnChartDataUnderPointHyp : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
  [Algebra K K'] [IsScalarTower Λ K K'] (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {l : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K')
  (V : PointSpace Λ K') (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O),
  StandardPointConstructionHyp Λ p κ K K' F₀ N X' V O Vp → MoveNormalFormOnChartData p F₀ N X' V Vp

def MoveOfChartSimilarityUnderPointHyp : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
  [Algebra K K'] [IsScalarTower Λ K K'] (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {l : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K')
  (V : PointSpace Λ K') (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O),
  StandardPointConstructionHyp Λ p κ K K' F₀ N X' V O Vp → MoveOfChartSimilarity p F₀ N X' V Vp

def MoveIsometryOnChartData : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
  [Algebra K K'] [IsScalarTower Λ K K'] (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {l : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K')
  (V : PointSpace Λ K'), 1 ≤ N →
  ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O),
  HasChartLocalExpansionDataOnBoundary p F₀ N X' V Vp → MonicPolynomialsHaveRoots Vp → StandingHypotheses p F₀ X' V Vp N → IsBase F₀.toEquivariantBoundaryVariety (some N) →
  BoundedSeminormsArePullbacks Vp κ → UntiltFieldIsValued Vp →
  ∀ (P Q Q' : UntiltPoint Vp Λ K' t) (r : ℝ≥0) (strict : Bool),
    P ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube X'.F V → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsMove (some N) X' P Q true → Q' ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube X'.F V →
    Real.toNNReal (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V (pullback X'.F.X X'.F.π) P) < r → r ≤ 1 → (strict = false → r < 1) →
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InBall (p := p) (π := pullback X'.F.X X'.F.π) (U := V) (AlgHom.id Λ K') Q Q' r strict →
    ∃ P', Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InBall (p := p) (π := pullback X'.F.X X'.F.π) (U := V) (AlgHom.id Λ K') P P' r strict ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsMove (some N) X' P' Q' true

def SupInvariantUnderMovesOnChartData : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
  [Algebra K K'] [IsScalarTower Λ K K'] (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) {l : ℕ} (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K')
  (V : PointSpace Λ K') (I T : IdealSheaf Λ K'), 1 ≤ N → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsInvertibleMonomialIdeal X'.F V T →
  ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O),
  HasChartLocalExpansionDataOnBoundary p F₀ N X' V Vp → MonicPolynomialsHaveRoots Vp → StandingHypotheses p F₀ X' V Vp N → IsBase F₀.toEquivariantBoundaryVariety (some N) →
  BoundedSeminormsArePullbacks Vp κ → UntiltFieldIsValued Vp → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsStableOn Vp t (some N) X' V V I →
  (∀ P ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube (V := Vp) (t := t) X'.F V, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V (pullback X'.F.X X'.F.π) P < Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V T P ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V T P < 1) →
  ∀ P ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube (V := Vp) (t := t) X'.F V,
    (∀ Q, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsMove (some N) X' P Q true → ballSupNorm X'.F V T I Q = ballSupNorm X'.F V T I P) ∧
    (∀ Q, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InBall (p := p) (π := pullback X'.F.X X'.F.π) (U := V) (AlgHom.id Λ K') P Q (Real.toNNReal (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V T P)) false →
      ballSupNorm X'.F V T I Q = ballSupNorm X'.F V T I P)

def ChartLocalExpansionDataExistsOfWindow : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
    [Algebra K K'] [IsScalarTower Λ K K'] (F₀ : InvertibleBoundaryVariety Λ K 0 p t) (N : ℕ) (l : ℕ)
    (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l K') (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O),
    WindowPremises Λ p κ t F₀ (some N) Vp → BoundaryContainsParameters X'.F t → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TubeCoveredByUntiltPoints Vp t X'.F → MonicPolynomialsHaveRoots Vp →
    ∀ V T r₀, WindowHypotheses (p := p) X'.F (fun V => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariant Vp t (some N) X' V) V T r₀ → HasChartLocalExpansionDataOnBoundary p F₀ N X' V Vp
end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
