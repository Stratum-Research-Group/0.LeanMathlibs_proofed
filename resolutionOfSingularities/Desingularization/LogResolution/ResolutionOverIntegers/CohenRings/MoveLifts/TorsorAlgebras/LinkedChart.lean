import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.BaseMovesAndIdentityPrinciple
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltChart
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb]
  {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV] [Algebra K₀ KV]
  [IsScalarTower Λ K₀ KV] {l : ℕ} {FV : EquivariantBoundaryVariety Λ KV l}

structure LinkedChart (TD : TiltProductData Vp Λ kb red KV t l FV) (ek : IsSurjectiveReductionWithKernel p red t) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t) (N : ℕ)
    (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV) (V : PointSpace Λ KV) where
  doubleChart : TiltChart TD ek
  tauData : GradedLocalExpansionDataAt p F₀ N X' V Vp doubleChart.P.numUnmatched doubleChart.R0
  eS : tauData.c.S ≃+* doubleChart.zc.S
  hn : tauData.c.n = doubleChart.zc.n
  ht : ∀ i, eS (tauData.c.C.coord i) = doubleChart.zc.C.coord (Fin.cast hn i)
  hα : ∀ i, doubleChart.zc.C.α (Fin.cast hn i) = tauData.c.C.α i
  hA : tauData.c.A = doubleChart.zc.A
  hσ : ∀ (a : tauData.c.A) (a' : doubleChart.zc.A) (s : tauData.c.S), (a : KV) = a' → tauData.c.fch.ι a = Ideal.Quotient.mk _ s →
    doubleChart.zc.fch.ι a' = Ideal.Quotient.mk _ (eS s)
  hxs : ∀ i, i ∈ tauData.c.C.xs ↔ Fin.cast hn i ∈ doubleChart.zc.C.xs
  hJ : doubleChart.P.J = doubleChart.zc.C.xs

variable {TD : TiltProductData Vp Λ kb red KV t l FV} {ek : IsSurjectiveReductionWithKernel p red t} {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ}
  {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV} {V : PointSpace Λ KV}

noncomputable def LinkedChart.residueMapOnChartRing (L : LinkedChart TD ek F₀ N X' V) (s : L.tauData.c.S) :
    L.doubleChart.D.Rb ⧸ Ideal.span {L.doubleChart.D.πRb} :=
  L.doubleChart.q (ofChartRing p L.doubleChart.zc.C L.doubleChart.P.J L.doubleChart.P.numUnmatched (L.eS s))

def LinkedChart.LiesUnder (L : LinkedChart TD ek F₀ N X' V) (φ : L.doubleChart.D.Rb →+* O) (j : L.tauData.c.S →+* WittVector p O)
    (τ : Fin L.tauData.c.n → O) : Prop :=
  Vp.v (φ L.doubleChart.D.πRb) = Vp.v (∏ i, τ i ^ L.tauData.c.C.α i) ∧
  ∀ (s : L.tauData.c.S) (x : L.doubleChart.D.Rb), Ideal.Quotient.mk _ x = L.residueMapOnChartRing s →
    φ x - WittVector.constantCoeff (j s) ∈ Ideal.span {φ L.doubleChart.D.πRb}

def AgreeOnTiltChart (L L' : LinkedChart TD ek F₀ N X' V) (φ : L.doubleChart.D.Rb →+* O) (φ' : L'.doubleChart.D.Rb →+* O) : Prop :=
  ∀ (y : TD.AAb) (x : L.doubleChart.D.Rb) (x' : L'.doubleChart.D.Rb), (x : TD.Kb) = y → (x' : TD.Kb) = y → φ x = φ' x'

def IsTransitionMatrixFamily {m : ℕ} (L : Fin m → LinkedChart TD ek F₀ N X' V)
    (r : ∀ a' a, Matrix (Fin (L a').tauData.cB.n) (Fin (L a).tauData.cB.n) (L a').doubleChart.D.Rb) (M'' : ℕ) : Prop :=
  (∀ a (x : (L a).doubleChart.D.Rb), (x : TD.Kb) = (L a).doubleChart.hb → r a a = x ^ M'' • (1 : Matrix _ _ (L a).doubleChart.D.Rb)) ∧
  (∀ a' a w, ((L a).doubleChart.hb : TD.Kb) ∈ TD.T.Fb.G.pc w → ∀ i k, (r a' a i k : TD.Kb) ∈ TD.T.Fb.G.pc (M'' • w)) ∧
  ∀ a' a (φ' : (L a').doubleChart.D.Rb →+* O), φ' (L a').doubleChart.D.πRb ≠ 0 → Vp.v (φ' (L a').doubleChart.D.πRb) < 1 →
    IsDVRLike Vp φ' (L a').doubleChart.D.πRb (∑ i, TD.α i) → ∀ x : (L a').doubleChart.D.Rb, (x : TD.Kb) = (L a).doubleChart.hb →
    (Vp.v (φ' x) ≠ 1 → ∀ i k, φ' (r a' a i k) ∈ Ideal.span {φ' (L a').doubleChart.D.πRb}) ∧
    ∀ (φ : (L a).doubleChart.D.Rb →+* O), AgreeOnTiltChart (L a) (L a') φ φ' →
      ∀ (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ KV t) (j : (L a).tauData.c.S →+* WittVector p O) (τ : Fin (L a).tauData.c.n → O)
        (j' : (L a').tauData.c.S →+* WittVector p O) (τ' : Fin (L a').tauData.c.n → O), P ∈ untiltTube X'.F V →
        IsChartLift (L a).tauData.c (AlgHom.id Λ KV) P j τ → IsChartLift (L a').tauData.c (AlgHom.id Λ KV) P j' τ' →
        (L a).LiesUnder φ j τ → (L a').LiesUnder φ' j' τ' → ∀ β : Fin (L a).tauData.cB.n → O,
        BaseMovesClose (L a).tauData (L a').tauData j j' (fun k => φ' x ^ M'' * β k) (fun i => ∑ k, φ' (r a' a i k) * β k)
          (Vp.v (∏ i, τ i ^ (L a).tauData.c.C.α i))
end

def ExistsTransitionMatrices (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] :
    Prop :=
  ExistsLocalBaseTransition Λ → BaseMovesCloseUnique Λ → IsBaseTransitionMatrixOne Λ →
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [FaithfulSMul Λ K₀] [Field KV] [Algebra Λ KV]
    [FaithfulSMul Λ KV] [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {l : ℕ} (FV : EquivariantBoundaryVariety Λ KV l)
    (TD : TiltProductData Vp Λ kb red KV t l FV) (ek : IsSurjectiveReductionWithKernel p red t) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t) (N : ℕ)
    (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV) (V : PointSpace Λ KV),
    FV.X = V → FV.G = X'.F.G → FV.π = pullback X'.F.X X'.F.π → FV.p = p → 1 ≤ N → F₀.p = p →
    Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsBase F₀.toEquivariantBoundaryVariety (some N) → ExistsWittBase p red t → MonicPolynomialsHaveRoots Vp →
    StandingHypotheses p F₀ X' V Vp N → ∀ (m : ℕ) (L : Fin m → LinkedChart TD ek F₀ N X' V),
    (∀ a, ∃ w, ((L a).doubleChart.hb : TD.Kb) ∈ TD.T.Fb.G.pc w) →
    ∃ (r : ∀ a' a, Matrix (Fin (L a').tauData.cB.n) (Fin (L a).tauData.cB.n) (L a').doubleChart.D.Rb) (M'' : ℕ), IsTransitionMatrixFamily L r M''

def LiesUnderOfAgree (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] :
    Prop :=
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [FaithfulSMul Λ K₀] [Field KV] [Algebra Λ KV]
    [FaithfulSMul Λ KV] [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {l : ℕ} (FV : EquivariantBoundaryVariety Λ KV l)
    (TD : TiltProductData Vp Λ kb red KV t l FV) (ek : IsSurjectiveReductionWithKernel p red t) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t) (N : ℕ)
    (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV) (V : PointSpace Λ KV),
    FV.X = V → FV.G = X'.F.G → FV.π = pullback X'.F.X X'.F.π → FV.p = p → 1 ≤ N → F₀.p = p →
    Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsBase F₀.toEquivariantBoundaryVariety (some N) → ExistsWittBase p red t → MonicPolynomialsHaveRoots Vp →
    StandingHypotheses p F₀ X' V Vp N → ∀ (L L' : LinkedChart TD ek F₀ N X' V) (φ : L.doubleChart.D.Rb →+* O) (φ' : L'.doubleChart.D.Rb →+* O),
    AgreeOnTiltChart L L' φ φ' → φ' L'.doubleChart.D.πRb ≠ 0 → Vp.v (φ' L'.doubleChart.D.πRb) < 1 →
    ∀ (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ KV t) (j' : L'.tauData.c.S →+* WittVector p O) (τ' : Fin L'.tauData.c.n → O), P ∈ untiltTube X'.F V →
      IsChartLift L'.tauData.c (AlgHom.id Λ KV) P j' τ' → L'.LiesUnder φ' j' τ' →
      ∃ (j : L.tauData.c.S →+* WittVector p O) (τ : Fin L.tauData.c.n → O),
        IsChartLift L.tauData.c (AlgHom.id Λ KV) P j τ ∧ L.LiesUnder φ j τ

section
variable {Λ KV : Type u} [CommRing Λ] [Field KV] [Algebra Λ KV] {π : IdealSheaf Λ KV} {U : PointSpace Λ KV}

abbrev chartElement (c : ZariskiChart p π U) (s : c.A) : KV := (s : KV)

noncomputable def componentEquation (c : ZariskiChart p π U) (J : Finset (Fin c.n)) {r r' : ℕ}
    (lab : Fin r ≃ ↥J ⊕ Fin r') (k : Fin r) : KV :=
  match lab k with
  | Sum.inl i => chartElement c (c.xA i)
  | Sum.inr _ => 1

structure DefineSamePoint (c₁ c₂ : ZariskiChart p π U) (J₁ : Finset (Fin c₁.n)) (J₂ : Finset (Fin c₂.n))
    {r r₁ r₂ : ℕ} (lab₁ : Fin r ≃ ↥J₁ ⊕ Fin r₁) (lab₂ : Fin r ≃ ↥J₂ ⊕ Fin r₂) {W : Type u} [CommRing W]
    (u₁ : TorsorAlgebra p c₁.C J₁ r₁ →+* W) (u₂ : TorsorAlgebra p c₂.C J₂ r₂ →+* W) : Prop where
  cS : ∀ s₁ d₁ s₂ d₂, chartElement c₁ s₁ * chartElement c₂ d₂ = chartElement c₂ s₂ * chartElement c₁ d₁ →
    u₁ (ofChartAlgebra p c₁ J₁ r₁ s₁) * u₂ (ofChartAlgebra p c₂ J₂ r₂ d₂) = u₂ (ofChartAlgebra p c₂ J₂ r₂ s₂) * u₁ (ofChartAlgebra p c₁ J₁ r₁ d₁)
  cL : ∀ k s₁ d₁, chartElement c₁ s₁ * componentEquation c₂ J₂ lab₂ k = componentEquation c₁ J₁ lab₁ k * chartElement c₁ d₁ →
    u₂ (torsorVar p c₂.C J₂ r₂ (lab₂ k)) * u₁ (ofChartAlgebra p c₁ J₁ r₁ d₁) =
      u₁ (torsorVar p c₁.C J₁ r₁ (lab₁ k)) * u₁ (ofChartAlgebra p c₁ J₁ r₁ s₁)
  z12 : ∀ s₂, ∃ s₁ d₁, IsUnit (u₁ (ofChartAlgebra p c₁ J₁ r₁ d₁)) ∧ chartElement c₂ s₂ * chartElement c₁ d₁ = chartElement c₁ s₁
  z21 : ∀ s₁, ∃ s₂ d₂, IsUnit (u₂ (ofChartAlgebra p c₂ J₂ r₂ d₂)) ∧ chartElement c₁ s₁ * chartElement c₂ d₂ = chartElement c₂ s₂
  zx : ∀ k, ∃ s₁ d₁, IsUnit (u₁ (ofChartAlgebra p c₁ J₁ r₁ d₁)) ∧ IsUnit (u₁ (ofChartAlgebra p c₁ J₁ r₁ s₁)) ∧
    chartElement c₁ s₁ * componentEquation c₂ J₂ lab₂ k = componentEquation c₁ J₁ lab₁ k * chartElement c₁ d₁
  zπ : ∃ s₁ d₁, IsUnit (u₁ (ofChartAlgebra p c₁ J₁ r₁ d₁)) ∧
    chartElement c₂ (∏ i, c₂.xA i ^ c₂.C.α i) * chartElement c₁ d₁ = chartElement c₁ (∏ i, c₁.xA i ^ c₁.C.α i) * chartElement c₁ s₁
end

def ExistsOverlapLocalization (p : ℕ) [Fact p.Prime] : Prop :=
  TorsorAlgebraFormallyUnramified.{u} p → ∀ (Λ KV kb : Type u) [CommRing Λ] [Field KV] [Algebra Λ KV]
    (π : IdealSheaf Λ KV) (U : PointSpace Λ KV) (c₁ c₂ : ZariskiChart p π U) (J₁ : Finset (Fin c₁.n))
    (J₂ : Finset (Fin c₂.n)) (r r₁ r₂ : ℕ) (lab₁ : Fin r ≃ ↥J₁ ⊕ Fin r₁) (lab₂ : Fin r ≃ ↥J₂ ⊕ Fin r₂)
    (W : Type u) [CommRing W] (u₁ : TorsorAlgebra p c₁.C J₁ r₁ →+* W) (u₂ : TorsorAlgebra p c₂.C J₂ r₂ →+* W),
    J₂ ⊆ c₂.C.xs → DefineSamePoint c₁ c₂ J₁ J₂ lab₁ lab₂ u₁ u₂ →
    ∃ (ovl : TorsorAlgebra p c₂.C J₂ r₂ →+* Localization ((IsUnit.submonoid W).comap u₁))
      (ut : Localization ((IsUnit.submonoid W).comap u₁) →+* W),
      ut.comp (algebraMap _ _) = u₁ ∧ ut.comp ovl = u₂ ∧
      (∀ k, ovl (torsorCoord p c₂.C J₂ lab₂ k) = algebraMap _ _ (torsorCoord p c₁.C J₁ lab₁ k)) ∧
      (ovl.comp (polynomialToTorsorAlgebra p kb c₂.C J₂ lab₂)).FormallyUnramified

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions
