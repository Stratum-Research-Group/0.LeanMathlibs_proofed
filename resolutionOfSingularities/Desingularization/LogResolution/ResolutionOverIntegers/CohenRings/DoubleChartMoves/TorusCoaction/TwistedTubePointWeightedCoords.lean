import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.TwistedLiftPredicates
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.OpenMoves

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence
  Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (UntiltFieldIsValued)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [CharP kb p]

def ExistsTwistedTubePointOverMoveOfWeightedCoords : Prop :=
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [FaithfulSMul Λ K₀] [Field KV]
    [Algebra Λ KV] [FaithfulSMul Λ KV] [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {l : ℕ} (FV : EquivariantBoundaryVariety Λ KV l)
    (TD : TiltProductData Vp Λ kb red KV t l FV) (ek : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.IsSurjectiveReductionWithKernel p red t) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t) (N : ℕ)
    (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (KY : Type u) [Field KY] [Algebra kb KY]
    (Y : LinkedChartProductData TD ek F₀ N X' V r₀ KY) (hp : FV.p = p),
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltStandingHypotheses Vp red X'.F FV V ek → 1 ≤ N → F₀.p = p → Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsBase F₀.toEquivariantBoundaryVariety (some N) → UntiltFieldIsValued Vp →
    StandingHypotheses p F₀ X' V Vp N → 2 ≤ r₀ →
    (∀ R ∈ V, ∃ g, Tv R = spanIn R {g} ∧ pullback X'.F.X X'.F.π R = spanIn R {g ^ r₀}) →
    ∀ (tor : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LocalPresentation kb KY), Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsTorusPresentation Y.FY.G tor →
    ∀ (a : Fin Y.m) (Q P' : SpacePoint Vp Λ t X'.F V) (jQ : (Y.L a).doubleChart.zc.S →+* WittVector p O) (τQ ξ : Fin (Y.L a).doubleChart.zc.n → O)
      (ξe : Fin (Y.L a).doubleChart.P.numUnmatched → O) (c : Fin l → Oˣ),
      (∀ i, Vp.v ((c i : O) - 1) < 1) →
      IsChartLift (Y.L a).doubleChart.zc (AlgHom.id Λ KV) Q.1 jQ τQ → IsAdmissible Vp (Y.L a).doubleChart.zc.C τQ ξ →
      (∀ i, i ∉ (Y.L a).doubleChart.P.J → ξ i = 1) → (∀ e, Vp.v (ξe e) = 1) →
    ∀ ζQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TubePoint Y, (∀ x : Y.A a, ∃ c : O, HasValue Vp ζQ.1 x c) →
      (∀ k, HasValue Vp ζQ.1 (Y.ib (TD.tiltCoord k)) (Sum.elim (fun i => ξ i.1) ξe ((Y.L a).doubleChart.P.componentLabel k))) →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.LiesOver TD.T.toCompletionTiltPair TD.ι Y.ib ζQ.1 Q.1 →
    ∀ (𝒢 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GradedChart (p := p) (Y.L a).doubleChart.zc.C l),
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsGradedChartMap 𝒢 FV.G (Y.L a).doubleChart.zc.A ((Y.L a).doubleChart.zc.C.definingEquation p) (Y.L a).doubleChart.zc.fch.ι →
      (∀ i ∈ (Y.L a).doubleChart.zc.C.xs, (((Y.L a).doubleChart.zc.xA i : (Y.L a).doubleChart.zc.A) : KV) ∈ FV.G.pc (𝒢.wt i)) →
    ∀ (jc j'' : (Y.L a).doubleChart.zc.S →+* WittVector p O) (τ'' : Fin (Y.L a).doubleChart.zc.n → O),
      (∀ (w : Fin l → ℤ) (s : (Y.L a).doubleChart.zc.S), s ∈ 𝒢.𝒜 w → jc s = WittVector.teichmuller p (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.character c w) * jQ s) →
      IsChartLift (Y.L a).doubleChart.zc (AlgHom.id Λ KV) P'.1 j'' τ'' → IsAdmissible Vp (Y.L a).doubleChart.zc.C τ'' ξ →
      ReductionEq (Y.L a).doubleChart.zc.C jc j'' (admissibleMonomial (Y.L a).doubleChart.zc.C ξ) →
      ∃ ζ' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TubePoint Y, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.LiesOver TD.T.toCompletionTiltPair TD.ι Y.ib ζ'.1 P'.1 ∧ IsOpenMove Vp (Y.A a) tor ζQ.1 ζ'.1

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.OpenMoves
