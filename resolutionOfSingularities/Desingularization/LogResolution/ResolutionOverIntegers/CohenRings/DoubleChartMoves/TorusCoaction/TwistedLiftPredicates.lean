import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.TorusCoaction.OpenMoveTubePredicates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GradedChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.GradedDoubleChart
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

def ExistsTwistedLiftOfOpenMove : Prop :=
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [FaithfulSMul Λ K₀] [Field KV]
    [Algebra Λ KV] [FaithfulSMul Λ KV] [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {l : ℕ} (FV : EquivariantBoundaryVariety Λ KV l)
    (TD : TiltProductData Vp Λ kb red KV t l FV) (ek : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.IsSurjectiveReductionWithKernel p red t) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t) (N : ℕ)
    (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV) (V : PointSpace Λ KV) (Tv : IdealSheaf Λ KV) (r₀ : ℕ) (KY : Type u) [Field KY] [Algebra kb KY]
    (Y : LinkedChartProductData TD ek F₀ N X' V r₀ KY) (hp : FV.p = p),
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltStandingHypotheses Vp red X'.F FV V ek → 1 ≤ N → F₀.p = p → Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsBase F₀.toEquivariantBoundaryVariety (some N) → UntiltFieldIsValued Vp →
    StandingHypotheses p F₀ X' V Vp N → 2 ≤ r₀ →
    (∀ R ∈ V, ∃ g, Tv R = spanIn R {g} ∧ pullback X'.F.X X'.F.π R = spanIn R {g ^ r₀}) →
    ∀ (a : Fin Y.m) (P P' : SpacePoint Vp Λ t X'.F V) (j' : (Y.L a).doubleChart.zc.S →+* WittVector p O) (τ₀ ξ : Fin (Y.L a).doubleChart.zc.n → O)
      (ξe : Fin (Y.L a).doubleChart.P.numUnmatched → O) (ρ : (Y.L a).CoordAlgebra →+* O ⧸ Ideal.span {admissibleMonomial (Y.L a).doubleChart.zc.C ξ}),
      IsMove (some N) X' P.1 P'.1 true →
      IsChartLift (Y.L a).doubleChart.zc (AlgHom.id Λ KV) P.1 j' τ₀ → (∀ i, i ∉ (Y.L a).doubleChart.P.J → ξ i = 1) →
      (∀ e, Vp.v (ξe e) = 1) → IsAdmissible Vp (Y.L a).doubleChart.zc.C τ₀ ξ →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.IsReductionOnTorsorAlgebra (Y.L a).doubleChart.zc.C (Y.L a).doubleChart.P.J j' ξ ξe (admissibleMonomial (Y.L a).doubleChart.zc.C ξ) ρ →
      ∃ (β : Fin (Y.L a).tauData.cB.n → O) (c : Fin l → Oˣ), (∀ b, Vp.v (β b) < 1) ∧ (∀ i, Vp.v ((c i : O) - 1) < 1) ∧
        ∀ (ρB : Localization.Away (Y.τ a).h →+* O ⧸ Ideal.span {admissibleMonomial (Y.L a).doubleChart.zc.C ξ}),
          Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood.IsPointOfBasicOpen (Y.τ a) ρ (fun b => Ideal.Quotient.mk _ (β b)) ρB →
        ∀ (Q : SpacePoint Vp Λ t X'.F V) (jQ : (Y.L a).doubleChart.zc.S →+* WittVector p O) (τQ : Fin (Y.L a).doubleChart.zc.n → O),
          IsChartLift (Y.L a).doubleChart.zc (AlgHom.id Λ KV) Q.1 jQ τQ → IsAdmissible Vp (Y.L a).doubleChart.zc.C τQ ξ →
          Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.IsReductionOnTorsorAlgebra (Y.L a).doubleChart.zc.C (Y.L a).doubleChart.P.J jQ ξ ξe (admissibleMonomial (Y.L a).doubleChart.zc.C ξ) (ρB.comp (Y.τ a).tau) →
    ∀ (𝒢 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GradedChart (p := p) (Y.L a).doubleChart.zc.C l),
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsGradedChartMap 𝒢 FV.G (Y.L a).doubleChart.zc.A ((Y.L a).doubleChart.zc.C.definingEquation p) (Y.L a).doubleChart.zc.fch.ι →
        ∀ jc : (Y.L a).doubleChart.zc.S →+* WittVector p O, (∀ (w : Fin l → ℤ) (s : (Y.L a).doubleChart.zc.S), s ∈ 𝒢.𝒜 w →
            jc s = WittVector.teichmuller p (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.character c w) * jQ s) →
        ∃ (j'' : (Y.L a).doubleChart.zc.S →+* WittVector p O) (τ'' : Fin (Y.L a).doubleChart.zc.n → O),
          IsChartLift (Y.L a).doubleChart.zc (AlgHom.id Λ KV) P'.1 j'' τ'' ∧ IsAdmissible Vp (Y.L a).doubleChart.zc.C τ'' ξ ∧
          ReductionEq (Y.L a).doubleChart.zc.C jc j'' (admissibleMonomial (Y.L a).doubleChart.zc.C ξ)

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.OpenMoves
