import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.HomogeneousCoverDictionaryInput
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.ZeroSectionNeighborhoods.ZeroSectionNeighborhoodMap
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.OpenMoves

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence
  Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (UntiltFieldIsValued)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def ExistsPointOfBasicOpen (Vp : PerfectCompleteValuation p O) : Prop :=
  ∀ (E : Type u) [CommRing E] (nB : ℕ) (τ : Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood.ZeroSectionNbhdMap E nB) (ϖ : O) (ρ : E →+* O ⧸ Ideal.span {ϖ}) (β : Fin nB → O),
    (∀ c, Vp.v (β c) < 1) → ∃ ρB : Localization.Away τ.h →+* O ⧸ Ideal.span {ϖ},
      Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood.IsPointOfBasicOpen τ ρ (fun c => Ideal.Quotient.mk _ (β c)) ρB

section
variable (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [CharP kb p]

def ExistsPolynomialExtensionOfTubeChart : Prop :=
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [FaithfulSMul Λ K₀] [Field KV]
    [Algebra Λ KV] [FaithfulSMul Λ KV] [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {l : ℕ} (FV : EquivariantBoundaryVariety Λ KV l)
    (TD : TiltProductData Vp Λ kb red KV t l FV) (ek : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.IsSurjectiveReductionWithKernel p red t) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t) (N : ℕ)
    (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (KY : Type u) [Field KY] [Algebra kb KY]
    (Y : LinkedChartProductData TD ek F₀ N X' V r₀ KY) (hp : FV.p = p),
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltStandingHypotheses Vp red X'.F FV V ek → 1 ≤ N → F₀.p = p → Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsBase F₀.toEquivariantBoundaryVariety (some N) → UntiltFieldIsValued Vp →
    StandingHypotheses p F₀ X' V Vp N → 2 ≤ r₀ →
    (∀ R ∈ V, ∃ g, Tv R = spanIn R {g} ∧ pullback X'.F.X X'.F.π R = spanIn R {g ^ r₀}) →
    ∀ a : Fin Y.m, ∃ E : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ProductExtension (Y.L a).doubleChart KY, E.ib = Y.ib ∧ E.A = Y.A a ∧ ((E.πA : KY) = (Y.πA a : KY)) ∧
      ∀ e (x : KY) (h1 : x ∈ E.A) (h2 : x ∈ Y.A a),
        (Ideal.Quotient.mk _ (⟨x, h1⟩ : E.A) = E.sπ e ↔ Ideal.Quotient.mk _ (⟨x, h2⟩ : Y.A a) = Y.sE a e)

def NearOfReductionInSmallBall : Prop :=
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [FaithfulSMul Λ K₀] [Field KV]
    [Algebra Λ KV] [FaithfulSMul Λ KV] [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {l : ℕ} (FV : EquivariantBoundaryVariety Λ KV l)
    (TD : TiltProductData Vp Λ kb red KV t l FV) (ek : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.IsSurjectiveReductionWithKernel p red t) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t) (N : ℕ)
    (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (KY : Type u) [Field KY] [Algebra kb KY]
    (Y : LinkedChartProductData TD ek F₀ N X' V r₀ KY) (hp : FV.p = p),
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltStandingHypotheses Vp red X'.F FV V ek → 1 ≤ N → F₀.p = p → Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsBase F₀.toEquivariantBoundaryVariety (some N) → UntiltFieldIsValued Vp →
    StandingHypotheses p F₀ X' V Vp N → 2 ≤ r₀ →
    (∀ R ∈ V, ∃ g, Tv R = spanIn R {g} ∧ pullback X'.F.X X'.F.π R = spanIn R {g ^ r₀}) →
    ∀ (a : Fin Y.m) (P Q : SpacePoint Vp Λ t X'.F V) (j' jQ : (Y.L a).doubleChart.zc.S →+* WittVector p O)
      (τ₀ τQ ξ : Fin (Y.L a).doubleChart.zc.n → O) (ξe : Fin (Y.L a).doubleChart.P.numUnmatched → O)
      (ρ : (Y.L a).CoordAlgebra →+* O ⧸ Ideal.span {admissibleMonomial (Y.L a).doubleChart.zc.C ξ})
      (β : Fin (Y.L a).tauData.cB.n → O) (ρB : Localization.Away (Y.τ a).h →+* O ⧸ Ideal.span {admissibleMonomial (Y.L a).doubleChart.zc.C ξ}),
      IsChartLift (Y.L a).doubleChart.zc (AlgHom.id Λ KV) P.1 j' τ₀ → (∀ i, i ∉ (Y.L a).doubleChart.P.J → ξ i = 1) →
      (∀ e, Vp.v (ξe e) = 1) → IsAdmissible Vp (Y.L a).doubleChart.zc.C τ₀ ξ →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.IsReductionOnTorsorAlgebra (Y.L a).doubleChart.zc.C (Y.L a).doubleChart.P.J j' ξ ξe (admissibleMonomial (Y.L a).doubleChart.zc.C ξ) ρ → (∀ c, Vp.v (β c) < 1) →
      Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood.IsPointOfBasicOpen (Y.τ a) ρ (fun c => Ideal.Quotient.mk _ (β c)) ρB →
      IsChartLift (Y.L a).doubleChart.zc (AlgHom.id Λ KV) Q.1 jQ τQ → IsAdmissible Vp (Y.L a).doubleChart.zc.C τQ ξ →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.IsReductionOnTorsorAlgebra (Y.L a).doubleChart.zc.C (Y.L a).doubleChart.P.J jQ ξ ξe (admissibleMonomial (Y.L a).doubleChart.zc.C ξ) (ρB.comp (Y.τ a).tau) →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear Vp (Y.L a).doubleChart.zc.C j' jQ

def ExistsCentredLiftOfNearPoint : Prop :=
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [FaithfulSMul Λ K₀] [Field KV]
    [Algebra Λ KV] [FaithfulSMul Λ KV] [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {l : ℕ} (FV : EquivariantBoundaryVariety Λ KV l)
    (TD : TiltProductData Vp Λ kb red KV t l FV) (ek : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.IsSurjectiveReductionWithKernel p red t) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t) (N : ℕ)
    (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (KY : Type u) [Field KY] [Algebra kb KY]
    (Y : LinkedChartProductData TD ek F₀ N X' V r₀ KY) (hp : FV.p = p),
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltStandingHypotheses Vp red X'.F FV V ek → 1 ≤ N → F₀.p = p → Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsBase F₀.toEquivariantBoundaryVariety (some N) → UntiltFieldIsValued Vp →
    StandingHypotheses p F₀ X' V Vp N → 2 ≤ r₀ →
    (∀ R ∈ V, ∃ g, Tv R = spanIn R {g} ∧ pullback X'.F.X X'.F.π R = spanIn R {g ^ r₀}) →
    ∀ (a : Fin Y.m) (P Q : SpacePoint Vp Λ t X'.F V) (P' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ TD.Kh t)
      (j' jQ : (Y.L a).doubleChart.zc.S →+* WittVector p O) (τ₀ τQ : Fin (Y.L a).doubleChart.zc.n → O),
      UntiltPointRestriction.IsRestriction TD.ι P' P.1 → P' ∈ boundaryPoints TD.T.F (spec (Y.L a).doubleChart.D.R) →
      IsChartLift (Y.L a).doubleChart.zc (AlgHom.id Λ KV) P.1 j' τ₀ →
      IsChartLift (Y.L a).doubleChart.zc (AlgHom.id Λ KV) Q.1 jQ τQ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear Vp (Y.L a).doubleChart.zc.C j' jQ →
      ∃ Q' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ TD.Kh t, UntiltPointRestriction.IsRestriction TD.ι Q' Q.1 ∧ Q' ∈ boundaryPoints TD.T.F (spec (Y.L a).doubleChart.D.R)

def ExistsTubePointWithAdjustedCoordinates : Prop :=
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [FaithfulSMul Λ K₀] [Field KV]
    [Algebra Λ KV] [FaithfulSMul Λ KV] [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {l : ℕ} (FV : EquivariantBoundaryVariety Λ KV l)
    (TD : TiltProductData Vp Λ kb red KV t l FV) (ek : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.IsSurjectiveReductionWithKernel p red t) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t) (N : ℕ)
    (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (KY : Type u) [Field KY] [Algebra kb KY]
    (Y : LinkedChartProductData TD ek F₀ N X' V r₀ KY) (hp : FV.p = p),
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltStandingHypotheses Vp red X'.F FV V ek → 1 ≤ N → F₀.p = p → Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsBase F₀.toEquivariantBoundaryVariety (some N) → UntiltFieldIsValued Vp →
    StandingHypotheses p F₀ X' V Vp N → 2 ≤ r₀ →
    (∀ R ∈ V, ∃ g, Tv R = spanIn R {g} ∧ pullback X'.F.X X'.F.π R = spanIn R {g ^ r₀}) →
    ∀ (a : Fin Y.m) (Q : SpacePoint Vp Λ t X'.F V) (jQ jQ' : (Y.L a).doubleChart.zc.S →+* WittVector p O)
      (τQ τQ' ξ ξ' : Fin (Y.L a).doubleChart.zc.n → O) (ξe ξe' : Fin (Y.L a).doubleChart.P.numUnmatched → O) (ζ₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TubePoint Y),
      IsChartLift (Y.L a).doubleChart.zc (AlgHom.id Λ KV) Q.1 jQ τQ → IsAdmissible Vp (Y.L a).doubleChart.zc.C τQ ξ →
      (∀ i, i ∉ (Y.L a).doubleChart.P.J → ξ i = 1) → (∀ e, Vp.v (ξe e) = 1) →
      IsChartLift (Y.L a).doubleChart.zc (AlgHom.id Λ KV) Q.1 jQ' τQ' → IsAdmissible Vp (Y.L a).doubleChart.zc.C τQ' ξ' →
      (∀ i, i ∉ (Y.L a).doubleChart.P.J → ξ' i = 1) → (∀ e, Vp.v (ξe' e) = 1) →
      (∀ x : Y.A a, ∃ c : O, HasValue Vp ζ₀.1 x c) →
      (∀ k, HasValue Vp ζ₀.1 (Y.ib (TD.tiltCoord k)) (Sum.elim (fun i => ξ' i.1) ξe' ((Y.L a).doubleChart.P.componentLabel k))) →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.LiesOver TD.T.toCompletionTiltPair TD.ι Y.ib ζ₀.1 Q.1 →
      ∃ ζQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TubePoint Y, (∀ x : Y.A a, ∃ c : O, HasValue Vp ζQ.1 x c) ∧
        (∀ k, HasValue Vp ζQ.1 (Y.ib (TD.tiltCoord k)) (Sum.elim (fun i => ξ i.1) ξe ((Y.L a).doubleChart.P.componentLabel k))) ∧
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.LiesOver TD.T.toCompletionTiltPair TD.ι Y.ib ζQ.1 Q.1

def ExistsOpenTorusMoveOverOpenMove : Prop :=
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [FaithfulSMul Λ K₀] [Field KV]
    [Algebra Λ KV] [FaithfulSMul Λ KV] [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {l : ℕ} (FV : EquivariantBoundaryVariety Λ KV l)
    (TD : TiltProductData Vp Λ kb red KV t l FV) (ek : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.IsSurjectiveReductionWithKernel p red t) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t) (N : ℕ)
    (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (KY : Type u) [Field KY] [Algebra kb KY]
    (Y : LinkedChartProductData TD ek F₀ N X' V r₀ KY) (hp : FV.p = p),
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltStandingHypotheses Vp red X'.F FV V ek → 1 ≤ N → F₀.p = p → Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsBase F₀.toEquivariantBoundaryVariety (some N) → UntiltFieldIsValued Vp →
    StandingHypotheses p F₀ X' V Vp N → 2 ≤ r₀ →
    (∀ R ∈ V, ∃ g, Tv R = spanIn R {g} ∧ pullback X'.F.X X'.F.π R = spanIn R {g ^ r₀}) →
    ∀ (tor : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LocalPresentation kb KY), Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsTorusPresentation Y.FY.G tor →
    ∀ (a : Fin Y.m) (P P' : SpacePoint Vp Λ t X'.F V) (j' : (Y.L a).doubleChart.zc.S →+* WittVector p O) (τ₀ ξ : Fin (Y.L a).doubleChart.zc.n → O)
      (ξe : Fin (Y.L a).doubleChart.P.numUnmatched → O) (ρ : (Y.L a).CoordAlgebra →+* O ⧸ Ideal.span {admissibleMonomial (Y.L a).doubleChart.zc.C ξ}),
      IsMove (some N) X' P.1 P'.1 true →
      IsChartLift (Y.L a).doubleChart.zc (AlgHom.id Λ KV) P.1 j' τ₀ → (∀ i, i ∉ (Y.L a).doubleChart.P.J → ξ i = 1) →
      (∀ e, Vp.v (ξe e) = 1) → IsAdmissible Vp (Y.L a).doubleChart.zc.C τ₀ ξ →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.IsReductionOnTorsorAlgebra (Y.L a).doubleChart.zc.C (Y.L a).doubleChart.P.J j' ξ ξe (admissibleMonomial (Y.L a).doubleChart.zc.C ξ) ρ →
      ∃ β : Fin (Y.L a).tauData.cB.n → O, (∀ c, Vp.v (β c) < 1) ∧
        ∀ (ρB : Localization.Away (Y.τ a).h →+* O ⧸ Ideal.span {admissibleMonomial (Y.L a).doubleChart.zc.C ξ}),
          Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood.IsPointOfBasicOpen (Y.τ a) ρ (fun c => Ideal.Quotient.mk _ (β c)) ρB →
        ∀ (Q : SpacePoint Vp Λ t X'.F V) (jQ : (Y.L a).doubleChart.zc.S →+* WittVector p O) (τQ : Fin (Y.L a).doubleChart.zc.n → O),
          IsChartLift (Y.L a).doubleChart.zc (AlgHom.id Λ KV) Q.1 jQ τQ → IsAdmissible Vp (Y.L a).doubleChart.zc.C τQ ξ →
          Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.IsReductionOnTorsorAlgebra (Y.L a).doubleChart.zc.C (Y.L a).doubleChart.P.J jQ ξ ξe (admissibleMonomial (Y.L a).doubleChart.zc.C ξ) (ρB.comp (Y.τ a).tau) →
        ∀ ζQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TubePoint Y, (∀ x : Y.A a, ∃ c : O, HasValue Vp ζQ.1 x c) →
          (∀ k, HasValue Vp ζQ.1 (Y.ib (TD.tiltCoord k)) (Sum.elim (fun i => ξ i.1) ξe ((Y.L a).doubleChart.P.componentLabel k))) →
          Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.LiesOver TD.T.toCompletionTiltPair TD.ι Y.ib ζQ.1 Q.1 →
          ∃ ζ' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TubePoint Y, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.LiesOver TD.T.toCompletionTiltPair TD.ι Y.ib ζ'.1 P'.1 ∧ IsOpenMove Vp (Y.A a) tor ζQ.1 ζ'.1

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.OpenMoves
