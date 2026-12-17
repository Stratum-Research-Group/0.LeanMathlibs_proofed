import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.DictionaryWithoutBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.ComponentEquationCompatibility
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.ProductChartData
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltFieldIsValued)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def TubeOrOpenMoveStep (Vp : PerfectCompleteValuation p O) {Λ : Type u} [CommRing Λ] {mt : ℕ} {t : Fin mt → Λ} {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀]
    [Field KV] [Algebra Λ KV] [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t} {l : ℕ} (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV) (N : ℕ)
    (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (Q Q' : SpacePoint Vp Λ t X'.F V) : Prop :=
  InBall (p := p) (π := pullback X'.F.X X'.F.π) (U := V) (AlgHom.id Λ KV) Q.1 Q'.1 (Real.toNNReal (untiltIdealNorm V Tv Q.1)) true ∨
    IsMove (some N) X' Q.1 Q'.1 true

def ExistsOpenMovePointOnLinkedChart (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb] : Prop :=
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [FaithfulSMul Λ K₀] [Field KV] [Algebra Λ KV]
    [FaithfulSMul Λ KV] [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {l : ℕ} (FV : EquivariantBoundaryVariety Λ KV l)
    (TD : TiltProductData Vp Λ kb red KV t l FV) (ek : IsSurjectiveReductionWithKernel p red t) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t) (N : ℕ)
    (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (L : LinkedChart TD ek F₀ N X' V)
    (τ : ZeroSectionNbhdMap L.CoordAlgebra L.tauData.cB.n) (hp : FV.p = p),
    FV.X = V → FV.G = X'.F.G → FV.π = pullback X'.F.X X'.F.π → 1 ≤ N → F₀.p = p → Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsBase F₀.toEquivariantBoundaryVariety (some N) →
    ExistsWittBase p red t → MonicPolynomialsHaveRoots Vp → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks Vp kb → UntiltFieldIsValued Vp → StandingHypotheses p F₀ X' V Vp N → 2 ≤ r₀ →
    (∀ R ∈ V, ∃ g, Tv R = spanIn R {g} ∧ pullback X'.F.X X'.F.π R = spanIn R {g ^ r₀}) → L.IsDescendedZeroSectionNbhdMap τ →
    ∀ (P : SpacePoint Vp Λ t X'.F V) (j' : L.doubleChart.zc.S →+* WittVector p O) (τ₀ ξ : Fin L.doubleChart.zc.n → O) (ξe : Fin L.doubleChart.P.numUnmatched → O)
      (ρ : L.CoordAlgebra →+* O ⧸ Ideal.span {admissibleMonomial L.doubleChart.zc.C ξ}) (β : Fin L.tauData.cB.n → O)
      (ρB : Localization.Away τ.h →+* O ⧸ Ideal.span {admissibleMonomial L.doubleChart.zc.C ξ}),
      IsChartLift L.doubleChart.zc (AlgHom.id Λ KV) P.1 j' τ₀ → IsAdmissible Vp L.doubleChart.zc.C τ₀ ξ → (∀ e, Vp.v (ξe e) = 1) →
      IsReductionOnTorsorAlgebra L.doubleChart.zc.C L.doubleChart.P.J j' ξ ξe (admissibleMonomial L.doubleChart.zc.C ξ) ρ → (∀ c, Vp.v (β c) < 1) →
      IsPointOfBasicOpen τ ρ (fun c => Ideal.Quotient.mk _ (β c)) ρB →
      ∃ Q : SpacePoint Vp Λ t X'.F V, Relation.ReflTransGen (TubeOrOpenMoveStep Vp X' N V Tv) P Q ∧
        ∃ (jQ : L.doubleChart.zc.S →+* WittVector p O) (τQ : Fin L.doubleChart.zc.n → O),
          IsChartLift L.doubleChart.zc (AlgHom.id Λ KV) Q.1 jQ τQ ∧ IsAdmissible Vp L.doubleChart.zc.C τQ ξ ∧
          IsReductionOnTorsorAlgebra L.doubleChart.zc.C L.doubleChart.P.J jQ ξ ξe (admissibleMonomial L.doubleChart.zc.C ξ) (ρB.comp τ.tau)

section
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb]
  {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV] [Algebra K₀ KV]
  [IsScalarTower Λ K₀ KV] {l : ℕ} {FV : EquivariantBoundaryVariety Λ KV l} {TD : TiltProductData Vp Λ kb red KV t l FV} {ek : IsSurjectiveReductionWithKernel p red t}
  {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ} {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV} {V : PointSpace Λ KV} {r₀ : ℕ} {KY : Type u} [Field KY] [Algebra kb KY]

def TubePoint (Y : LinkedChartProductData TD ek F₀ N X' V r₀ KY) : Type u :=
  {ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb KY // ∃ w ∈ Y.FY.tube {R | R ∈ Y.FY.X ∧ (1 : KY) ∉ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.pullback Y.FY.X Y.FY.π R}, LiesOverSeminormPoint ζ w}

def OpenMoveCharacterization (Y : LinkedChartProductData TD ek F₀ N X' V r₀ KY) (_hp : FV.p = p) (tor : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LocalPresentation kb KY) : Prop :=
  ∀ P P' : SpacePoint Vp Λ t X'.F V, IsMove (some N) X' P.1 P'.1 true →
    ∃ (a : Fin Y.m) (j' : (Y.L a).doubleChart.zc.S →+* WittVector p O) (τ₀ ξ : Fin (Y.L a).doubleChart.zc.n → O)
      (ξe : Fin (Y.L a).doubleChart.P.numUnmatched → O) (ρ : (Y.L a).CoordAlgebra →+* O ⧸ Ideal.span {admissibleMonomial (Y.L a).doubleChart.zc.C ξ})
      (β : Fin (Y.L a).tauData.cB.n → O) (ρB : Localization.Away (Y.τ a).h →+* O ⧸ Ideal.span {admissibleMonomial (Y.L a).doubleChart.zc.C ξ})
      (Q : SpacePoint Vp Λ t X'.F V),
      IsChartLift (Y.L a).doubleChart.zc (AlgHom.id Λ KV) P.1 j' τ₀ ∧ (∀ i, i ∉ (Y.L a).doubleChart.P.J → ξ i = 1) ∧
      (∀ e, Vp.v (ξe e) = 1) ∧ IsAdmissible Vp (Y.L a).doubleChart.zc.C τ₀ ξ ∧
      IsReductionOnTorsorAlgebra (Y.L a).doubleChart.zc.C (Y.L a).doubleChart.P.J j' ξ ξe (admissibleMonomial (Y.L a).doubleChart.zc.C ξ) ρ ∧ (∀ c, Vp.v (β c) < 1) ∧
      IsPointOfBasicOpen (Y.τ a) ρ (fun c => Ideal.Quotient.mk _ (β c)) ρB ∧
      (∃ (jQ : (Y.L a).doubleChart.zc.S →+* WittVector p O) (τQ : Fin (Y.L a).doubleChart.zc.n → O),
        IsChartLift (Y.L a).doubleChart.zc (AlgHom.id Λ KV) Q.1 jQ τQ ∧ IsAdmissible Vp (Y.L a).doubleChart.zc.C τQ ξ ∧
        IsReductionOnTorsorAlgebra (Y.L a).doubleChart.zc.C (Y.L a).doubleChart.P.J jQ ξ ξe (admissibleMonomial (Y.L a).doubleChart.zc.C ξ) (ρB.comp (Y.τ a).tau)) ∧
      ∃ ζQ ζ' : TubePoint Y, (∀ x : Y.A a, ∃ c : O, HasValue Vp ζQ.1 x c) ∧
        (∀ k, HasValue Vp ζQ.1 (Y.ib (TD.tiltCoord k)) (Sum.elim (fun i => ξ i.1) ξe ((Y.L a).doubleChart.P.componentLabel k))) ∧
        LiesOver TD.T.toCompletionTiltPair TD.ι Y.ib ζQ.1 Q.1 ∧ LiesOver TD.T.toCompletionTiltPair TD.ι Y.ib ζ'.1 P'.1 ∧
        Relation.ReflTransGen (fun z z' : TubePoint Y => ∃ a', IsOpenMove Vp (Y.A a') tor z.1 z'.1) ζQ ζ'
end

section
variable (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p] [Desingularization.LogResolution.FFiniteCharPos kb]

def OpenMoveCharacterizationOnLinkedChartProductData : Prop :=
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [FaithfulSMul Λ K₀] [Field KV] [Algebra Λ KV]
    [FaithfulSMul Λ KV] [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {l : ℕ} (FV : EquivariantBoundaryVariety Λ KV l)
    (TD : TiltProductData Vp Λ kb red KV t l FV) (ek : IsSurjectiveReductionWithKernel p red t) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t) (N : ℕ)
    (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (KY : Type u) [Field KY] [Algebra kb KY]
    (Y : LinkedChartProductData TD ek F₀ N X' V r₀ KY) (hp : FV.p = p) (tor : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LocalPresentation kb KY),
    TiltStandingHypotheses Vp red X'.F FV V ek → 1 ≤ N → F₀.p = p → Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsBase F₀.toEquivariantBoundaryVariety (some N) → UntiltFieldIsValued Vp → StandingHypotheses p F₀ X' V Vp N → 2 ≤ r₀ →
    (∀ R ∈ V, ∃ g, Tv R = spanIn R {g} ∧ pullback X'.F.X X'.F.π R = spanIn R {g ^ r₀}) →
    Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsTorusPresentation Y.FY.G tor → OpenMoveCharacterization Y hp tor

def ExistsDictionaryInputWithBase : Prop :=
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [FaithfulSMul Λ K₀] [Field KV] [Algebra Λ KV]
    [FaithfulSMul Λ KV] [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t) {l : ℕ} (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV)
    (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ N : ℕ),
    HasWittBaseOver p red t → WindowPremises Λ p kb t F₀ (some N) Vp → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters X'.F t → TubeCoveredByUntiltPoints Vp t X'.F → MonicPolynomialsHaveRoots Vp →
    WindowHypotheses (p := p) X'.F (fun V => IsEquivariant Vp t (some N) X' V) V Tv r₀ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.IsBoundaryNonemptyConnected X'.F V →
    ∃ I : CorrespondenceData Vp Λ kb red X'.F V Tv r₀ (fun P Q : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ KV t => IsMove (some N) X' P Q true), BoundaryComponentsPrime I.tiltData ∧ MoveRelRealizedByTorusSteps I
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
