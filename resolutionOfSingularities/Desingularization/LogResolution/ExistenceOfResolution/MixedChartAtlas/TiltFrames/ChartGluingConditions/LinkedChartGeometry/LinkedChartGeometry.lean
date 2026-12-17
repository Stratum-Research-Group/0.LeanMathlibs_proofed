import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ChartGluingConditions.LinkedChart.LinkedChart
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ProductDoubleChartOverData.ProductDoubleChartOverData
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.TiltChart.TiltChart
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.TorsorAlgebra
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.GradedDeformations
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftsAndReductions
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TiltWithProductCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.NormalizedBlowupModels.ToricLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ChartGluingConditions.LinkedChartGeometry.LinkedChartGeometry
universe u

section

open NNReal

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] [Algebra Λ (WittVector p O)] [Algebra kb O]
  {red : Λ →+* kb} {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV] [Algebra K₀ KV]
  [IsScalarTower Λ K₀ KV] {l : ℕ} {FV : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety Λ KV l}
  {TD : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltWithProductCharts Vp Λ kb red KV l FV} {ek : kb →+* ZMod p} {F₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety Λ K₀ 0} {N : ℕ}
  {X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l KV} {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace Λ KV}

abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ChartGluingConditions.LinkedChart.CoordAlgebra (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) : Type u := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.TorsorAlgebra p L.doubleChart.zariskiChart.C L.doubleChart.productChart.matchedCoords L.doubleChart.productChart.numUnmatched

def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ChartGluingConditions.LinkedChart.IsReductionOf (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) {C : Type u} [CommRing C] (f : C) (x : Fin TD.r → C)
    (u : L.CoordAlgebra →+* C ⧸ Ideal.span {f}) (φ : C →+* O) (j : L.tauData.c.S →+* WittVector p O) : Prop :=
  (∀ (s : L.tauData.c.S) (c : C), Ideal.Quotient.mk _ c = u (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ofChartRing p L.doubleChart.zariskiChart.C L.doubleChart.productChart.matchedCoords L.doubleChart.productChart.numUnmatched (L.chartRingEquiv s)) →
    φ c - WittVector.constantCoeff (j s) ∈ Ideal.span {φ f}) ∧
  (∀ k (hk : k ∈ L.doubleChart.productChart.matchedSet) (c : C),
    Ideal.Quotient.mk _ c = u (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.torsorVar p L.doubleChart.zariskiChart.C L.doubleChart.productChart.matchedCoords L.doubleChart.productChart.numUnmatched (L.doubleChart.productChart.componentLabel k)) →
    ∃ la : O, la * WittVector.constantCoeff (j (L.chartRingEquiv.symm (L.doubleChart.zariskiChart.C.coord (L.doubleChart.productChart.matching ⟨k, hk⟩).1))) = φ (x k) ∧
      φ c - la ∈ Ideal.span {φ f}) ∧
  ∀ k, k ∉ L.doubleChart.productChart.matchedSet → ∀ c : C, Ideal.Quotient.mk _ c = u (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.torsorVar p L.doubleChart.zariskiChart.C L.doubleChart.productChart.matchedCoords L.doubleChart.productChart.numUnmatched (L.doubleChart.productChart.componentLabel k)) →
    φ c - φ (x k) ∈ Ideal.span {φ f}

structure _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ChartGluingConditions.LinkedChartGeometry (TD : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltWithProductCharts Vp Λ kb red KV l FV) (ek : kb →+* ZMod p) (F₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety Λ K₀ 0) (N : ℕ)
    (X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l KV) (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace Λ KV) (KY : Type u) [Field KY] [Algebra kb KY] where
  numCharts : ℕ
  linkedChart : Fin numCharts → _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ChartGluingConditions.LinkedChart TD ek F₀ N X' V
  r : ∀ a' a, Matrix (Fin (linkedChart a').tauData.cB.n) (Fin (linkedChart a).tauData.cB.n) (linkedChart a').doubleChart.doubleChart.Rb
  M'' : ℕ
  rho : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ChartGluingConditions.IsTransitionMatrixFamily linkedChart r M''
  tiltEmbedding : TD.Kb →ₐ[kb] KY
  β : ∀ a, Fin (linkedChart a).tauData.cB.n → KY
  chartAlgebra : Fin numCharts → Subalgebra kb KY
  chart : ∀ a, _root_.Desingularization.LogRegularModels.IsAffineChart (chartAlgebra a)
  tiltEmbedding_mem_chartAlgebra : ∀ a (x : (linkedChart a).doubleChart.doubleChart.Rb), tiltEmbedding (x : TD.Kb) ∈ chartAlgebra a
  hβ : ∀ a' a c, β a c ∈ chartAlgebra a'
  XA : ∀ a, Fin TD.r → chartAlgebra a
  hXA : ∀ a k, (XA a k : KY) = tiltEmbedding (TD.Xb k)
  πA : ∀ a, chartAlgebra a
  hπA : ∀ a, (πA a : KY) = tiltEmbedding ((linkedChart a).doubleChart.doubleChart.πRb : TD.Kb) ∧ πA a = ∏ k, XA a k ^ TD.α k
  hprime : ∀ a, ∀ R ∈ _root_.Desingularization.LogRegularModels.spec (chartAlgebra a), ∀ k, ∃ h : tiltEmbedding (TD.Xb k) ∈ R, Prime (⟨_, h⟩ : R) ∨ IsUnit (⟨_, h⟩ : R)
  bY : ∀ a, Fin (linkedChart a).tauData.cB.n → chartAlgebra a
  hbY : ∀ a' i, (bY a' i : KY) = ∑ a, ∑ c, tiltEmbedding (r a' a i c : TD.Kb) * β a c
  sE : ∀ a, (linkedChart a).CoordAlgebra →+* chartAlgebra a ⧸ Ideal.span {πA a}
  tE : ∀ a, (linkedChart a).CoordAlgebra →+* chartAlgebra a ⧸ Ideal.span {πA a}
  hsE : ∀ a e (x : (linkedChart a).doubleChart.doubleChart.Rb), Ideal.Quotient.mk _ x = (linkedChart a).doubleChart.torsorMap e →
    sE a e = Ideal.Quotient.mk _ ⟨tiltEmbedding (x : TD.Kb), tiltEmbedding_mem_chartAlgebra a x⟩
  pte : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp → ∀ a (φ : chartAlgebra a →+* O), φ (πA a) ≠ 0 → Vp.v (φ (πA a)) < 1 →
    ∀ (j : (linkedChart a).tauData.c.S →+* WittVector p O) (τ : Fin (linkedChart a).tauData.c.n → O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp (linkedChart a).tauData.c.C j τ →
    Vp.v (φ (πA a)) = Vp.v (∏ i, τ i ^ (linkedChart a).tauData.c.C.α i) → (linkedChart a).IsReductionOf (πA a) (XA a) (sE a) φ j →
    ∀ jb : (linkedChart a).tauData.cB.S →+* WittVector p O,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsMoveLift Vp (linkedChart a).tauData.cB.C N (j.comp (linkedChart a).tauData.B.L.Φ) (fun c => φ (bY a c)) jb → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (jb ((linkedChart a).tauData.cB.C.equation p)) →
      ∃ (jQ : (linkedChart a).tauData.c.S →+* WittVector p O) (τQ : Fin (linkedChart a).tauData.c.n → O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp (linkedChart a).tauData.c.C jQ τQ ∧
        _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.IsNear Vp (linkedChart a).tauData.cB.C N jb (jQ.comp (linkedChart a).tauData.B.L.Φ) (fun v => j ((linkedChart a).tauData.B.v v)) (fun v => jQ ((linkedChart a).tauData.B.v v))
          (Vp.v (∏ i, τ i ^ (linkedChart a).tauData.c.C.α i)) ∧
        (linkedChart a).IsReductionOf (πA a) (XA a) (tE a) φ jQ

end

end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames.ChartGluingConditions.LinkedChartGeometry.LinkedChartGeometry
