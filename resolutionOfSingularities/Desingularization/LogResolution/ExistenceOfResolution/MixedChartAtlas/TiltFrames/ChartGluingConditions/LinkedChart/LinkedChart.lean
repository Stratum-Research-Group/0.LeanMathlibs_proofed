import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.BaseMoveIdentityPrinciple.BaseMoveIdentityPrinciple
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ProductDoubleChartOverData.ProductDoubleChartOverData
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.TiltChart.TiltChart
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.TorsorAlgebra
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.GradedDeformations
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TiltWithProductCharts
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.GradedLocalTau
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ChartGluingConditions.LinkedChart.LinkedChart
universe u

section

open NNReal

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] [Algebra Λ (WittVector p O)] [Algebra kb O]
  {red : Λ →+* kb} {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV] [Algebra K₀ KV]
  [IsScalarTower Λ K₀ KV] {l : ℕ} {FV : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety Λ KV l}

structure _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ChartGluingConditions.LinkedChart (TD : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltWithProductCharts Vp Λ kb red KV l FV) (ek : kb →+* ZMod p) (F₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety Λ K₀ 0) (N : ℕ)
    (X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l KV) (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace Λ KV) where
  doubleChart : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.TiltChart TD ek
  tauData : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.GradedLocalTau p F₀ N X' V Vp doubleChart.productChart.numUnmatched doubleChart.basePoint
  chartRingEquiv : tauData.c.S ≃+* doubleChart.zariskiChart.S
  hn : tauData.c.n = doubleChart.zariskiChart.n
  ht : ∀ i, chartRingEquiv (tauData.c.C.coord i) = doubleChart.zariskiChart.C.coord (Fin.cast hn i)
  hα : ∀ i, doubleChart.zariskiChart.C.α (Fin.cast hn i) = tauData.c.C.α i
  hσ : ∀ s, ((doubleChart.zariskiChart.σ (chartRingEquiv s) : doubleChart.zariskiChart.A) : KV) = ((tauData.c.σ s : tauData.c.A) : KV)
  hxs : ∀ i, i ∈ tauData.c.C.xs ↔ Fin.cast hn i ∈ doubleChart.zariskiChart.C.xs
  hJ : doubleChart.productChart.matchedCoords = doubleChart.zariskiChart.C.xs

variable {TD : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltWithProductCharts Vp Λ kb red KV l FV} {ek : kb →+* ZMod p} {F₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety Λ K₀ 0} {N : ℕ}
  {X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l KV} {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace Λ KV}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ChartGluingConditions.LinkedChart.residueMapOnChartRing (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) (s : L.tauData.c.S) :
    L.doubleChart.doubleChart.Rb ⧸ Ideal.span {L.doubleChart.doubleChart.πRb} :=
  L.doubleChart.torsorMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ofChartRing p L.doubleChart.zariskiChart.C L.doubleChart.productChart.matchedCoords L.doubleChart.productChart.numUnmatched (L.chartRingEquiv s))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ChartGluingConditions.LinkedChart.LiesUnder (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) (φ : L.doubleChart.doubleChart.Rb →+* O) (j : L.tauData.c.S →+* WittVector p O)
    (τ : Fin L.tauData.c.n → O) : Prop :=
  Vp.v (φ L.doubleChart.doubleChart.πRb) = Vp.v (∏ i, τ i ^ L.tauData.c.C.α i) ∧
  ∀ (s : L.tauData.c.S) (x : L.doubleChart.doubleChart.Rb), Ideal.Quotient.mk _ x = L.residueMapOnChartRing s →
    φ x - WittVector.constantCoeff (j s) ∈ Ideal.span {φ L.doubleChart.doubleChart.πRb}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ChartGluingConditions.AgreeOnTiltChart (L L' : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) (φ : L.doubleChart.doubleChart.Rb →+* O) (φ' : L'.doubleChart.doubleChart.Rb →+* O) : Prop :=
  ∀ (y : TD.AAb) (x : L.doubleChart.doubleChart.Rb) (x' : L'.doubleChart.doubleChart.Rb), (x : TD.Kb) = y → (x' : TD.Kb) = y → φ x = φ' x'

set_option synthInstance.maxHeartbeats 150000 in
def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ChartGluingConditions.IsTransitionMatrixFamily {m : ℕ} (L : Fin m → _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ChartGluingConditions.LinkedChart TD ek F₀ N X' V)
    (r : ∀ a' a, Matrix (Fin (L a').tauData.cB.n) (Fin (L a).tauData.cB.n) (L a').doubleChart.doubleChart.Rb) (M'' : ℕ) : Prop :=
  (∀ a (x : (L a).doubleChart.doubleChart.Rb), (x : TD.Kb) = (L a).doubleChart.tiltDenominator → r a a = x ^ M'' • (1 : Matrix _ _ (L a).doubleChart.doubleChart.Rb)) ∧
  (∀ a' a w, ((L a).doubleChart.tiltDenominator : TD.Kb) ∈ TD.T.Fb.G.pc w → ∀ i k, (r a' a i k : TD.Kb) ∈ TD.T.Fb.G.pc (M'' • w)) ∧
  ∀ a' a (φ' : (L a').doubleChart.doubleChart.Rb →+* O), φ' (L a').doubleChart.doubleChart.πRb ≠ 0 → Vp.v (φ' (L a').doubleChart.doubleChart.πRb) < 1 →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.BaseMoveIdentityPrinciple.IsDVRLike Vp φ' (L a').doubleChart.doubleChart.πRb (∑ i, TD.α i) → ∀ x : (L a').doubleChart.doubleChart.Rb, (x : TD.Kb) = (L a).doubleChart.tiltDenominator →
    (Vp.v (φ' x) ≠ 1 → ∀ i k, φ' (r a' a i k) ∈ Ideal.span {φ' (L a').doubleChart.doubleChart.πRb}) ∧
    ∀ (φ : (L a).doubleChart.doubleChart.Rb →+* O), _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ChartGluingConditions.AgreeOnTiltChart (L a) (L a') φ φ' →
      ∀ (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp Λ KV) (j : (L a).tauData.c.S →+* WittVector p O) (τ : Fin (L a).tauData.c.n → O)
        (j' : (L a').tauData.c.S →+* WittVector p O) (τ' : Fin (L a').tauData.c.n → O), P ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltTube X'.F V →
        _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsChartLift (L a).tauData.c (AlgHom.id Λ KV) P j τ → _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsChartLift (L a').tauData.c (AlgHom.id Λ KV) P j' τ' →
        (L a).LiesUnder φ j τ → (L a').LiesUnder φ' j' τ' → ∀ β : Fin (L a).tauData.cB.n → O,
        _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.BaseMoveIdentityPrinciple.BaseMovesClose (L a).tauData (L a').tauData j j' (fun k => φ' x ^ M'' * β k) (fun i => ∑ k, φ' (r a' a i k) * β k)
          (Vp.v (∏ i, τ i ^ (L a).tauData.c.C.α i))
end

end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ChartGluingConditions.LinkedChart.LinkedChart
