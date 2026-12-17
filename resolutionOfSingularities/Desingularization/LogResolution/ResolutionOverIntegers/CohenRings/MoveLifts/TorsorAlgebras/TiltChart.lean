import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.ProductDoubleChartData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TorsorAlgebraReduction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StrictChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedTaylorPresentation
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

structure TiltChart {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {FV : EquivariantBoundaryVariety Λ KV j}
    (TD : TiltProductData Vp Λ kb red KV t j FV) (ek : IsSurjectiveReductionWithKernel p red t) where
  zc : ZariskiChart p (pullback FV.X FV.π) FV.X
  kap : KerLeKerReduction red zc
  gradedStrictChart : IsHomogeneousZariskiChart FV zc
  R0 : Subalgebra Λ KV
  R0_mem : R0 ∈ spec zc.A
  R0_bd : (1 : KV) ∉ pullback FV.X FV.π R0
  D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ TD.Kh kb TD.Kb
  mem : D ∈ TD.T.ch
  P : ProductDoubleChartOverData FV TD.T.F.G TD.ι TD.coord D zc
  grD : IsGradedDoubleChart TD.T.F.G TD.T.Fb.G D
  g : TD.AA
  hb : TD.AAb
  g_ne : (g : TD.Kh) ≠ 0
  hR : D.R = adjoinInverse TD.AA (g : TD.Kh)
  invR : TD.T.F.G.IsHomogeneous D.R
  hb_ne : (hb : TD.Kb) ≠ 0
  hRb : D.Rb = adjoinInverse TD.AAb (hb : TD.Kb)
  invRb : TD.T.Fb.G.IsHomogeneous D.Rb
  hκ : TD.residueEquiv (Ideal.Quotient.mk _ g) = Ideal.Quotient.mk _ hb
  overR : ∃ R ∈ spec D.R, (∀ x ∈ R0, TD.ι x ∈ R) ∧ ∀ x ∈ nonUnitsIn R0, TD.ι x ∈ nonUnitsIn R
  q : TorsorAlgebra p zc.C P.J P.numUnmatched →+* D.Rb ⧸ Ideal.span {D.πRb}
  φb : Fin P.e → D.Rb
  q_kb : ∀ c : kb, q (residueFieldToTorsorAlgebraOfChart p ek kap P.J P.numUnmatched c) = algebraMap kb _ c
  q_S : ∀ (a : zc.A) (xb : D.Rb), CorrespondModUniformizer TD g hb (TD.ι (a : KV)) xb → q (ofChartAlgebra p zc P.J P.numUnmatched a) = Ideal.Quotient.mk _ xb
  q_lam : ∀ i (hi : i ∈ P.I) (xb : D.Rb), CorrespondModUniformizer TD g hb (P.lam i : TD.Kh) xb →
    q (torsorVar p zc.C P.J P.numUnmatched (Sum.inl (P.μ ⟨i, hi⟩))) = Ideal.Quotient.mk _ xb
  q_X : ∀ i (hi : i ∉ P.I) (xb : D.Rb), (xb : TD.Kb) = TD.tiltCoord i →
    q (torsorVar p zc.C P.J P.numUnmatched (Sum.inr (Fintype.equivFin _ ⟨i, hi⟩))) = Ideal.Quotient.mk _ xb
  φb_cpt : ∀ k, CorrespondModUniformizer TD g hb (P.phi k : TD.Kh) (φb k)
  gen : ∀ f : D.Rb, ∃ u w : D.Rb, IsUnit (Ideal.Quotient.mk (Ideal.span {D.πRb}) w) ∧
    Ideal.Quotient.mk (Ideal.span {D.πRb}) (f * w) = Ideal.Quotient.mk _ u ∧
    Ideal.Quotient.mk (Ideal.span {D.πRb}) u ∈ Algebra.adjoin kb (Set.range q ∪ Set.range (fun k => Ideal.Quotient.mk _ (φb k))) ∧
    Ideal.Quotient.mk (Ideal.span {D.πRb}) w ∈ Algebra.adjoin kb (Set.range q ∪ Set.range (fun k => Ideal.Quotient.mk _ (φb k)))
  xbD : Fin D.n → D.Rb
  hxbD : ∀ l, D.ιb (xbD l) = Ideal.Quotient.mk _ (D.C.coord l)
  hxbW : ∀ l, ∃ g, (xbD l : TD.Kb) ∈ TD.T.Fb.G.pc g
  pb : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsPBasisOfRing p xbD

namespace TiltChart
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {FV : EquivariantBoundaryVariety Λ KV j}
    {TD : TiltProductData Vp Λ kb red KV t j FV} {ek : IsSurjectiveReductionWithKernel p red t} (CD : TiltChart TD ek)

def radiusCoordIndex (m : Fin CD.zc.n) : Fin CD.D.n :=
  if h : m ∈ CD.P.J then CD.P.σ.symm (Sum.inr (Sum.inr (Sum.inl ⟨(CD.P.μ.symm ⟨m, h⟩).1, (CD.P.μ.symm ⟨m, h⟩).2⟩)))
  else CD.P.σ.symm (Sum.inr (Sum.inl ⟨m, h⟩))

def tiltCoord (a : Fin TD.r) : TD.Kb := (CD.xbD (CD.P.σ.symm (Sum.inl a)) : TD.Kb)
def radiusCoord (m : Fin CD.zc.n) : TD.Kb := (CD.xbD (CD.radiusCoordIndex m) : TD.Kb)
def unitCoord (k : Fin CD.P.e) : TD.Kb := (CD.xbD (CD.P.σ.symm (Sum.inr (Sum.inr (Sum.inr k)))) : TD.Kb)

def mixedCoord : MixedCoordinates TD.Kb TD.r := ⟨CD.zc.n, CD.P.e, CD.tiltCoord, CD.radiusCoord, CD.unitCoord⟩

end TiltChart

def ExistsFiniteTiltChartCover (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] :
    Prop :=
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} (FV : EquivariantBoundaryVariety Λ KV j)
    (TD : TiltProductData Vp Λ kb red KV t j FV) (ek : IsSurjectiveReductionWithKernel p red t), FV.p = p → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters FV t →
    (good : ZariskiChart p (pullback FV.X FV.π) FV.X → Subalgebra Λ KV → Prop) →
    (∀ R₀ ∈ FV.X, (1 : KV) ∉ pullback FV.X FV.π R₀ →
      ∃ zc : ZariskiChart p (pullback FV.X FV.π) FV.X, IsHomogeneousZariskiChart FV zc ∧ R₀ ∈ spec zc.A ∧ good zc R₀) →
    ∃ (m : ℕ) (CD : Fin m → TiltChart TD ek), (∀ a, good (CD a).zc (CD a).R0) ∧
      (∀ Rb ∈ TD.T.Fb.X, (1 : TD.Kb) ∉ pullback TD.T.Fb.X TD.T.Fb.π Rb → ∃ a, Rb ∈ spec (CD a).D.Rb) ∧
      ∃ xa : TD.AAb, (xa : TD.Kb) = ∏ i, TD.tiltCoord i ^ TD.α i ∧
        (1 : TD.AAb) ∈ Ideal.span (insert xa (Set.range (fun a => (CD a).hb)))

def TiltChartCoordinatesCompatible (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] : Prop :=
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} (FV : EquivariantBoundaryVariety Λ KV j)
    (TD : TiltProductData Vp Λ kb red KV t j FV) (ek : IsSurjectiveReductionWithKernel p red t) (CD : TiltChart TD ek),
    (∀ a, CD.tiltCoord a = TD.tiltCoord a) ∧
    (∀ a, CD.q (torsorCoord p CD.zc.C CD.P.J CD.P.componentLabel a) = Ideal.Quotient.mk _ (CD.xbD (CD.P.σ.symm (Sum.inl a)))) ∧
    (∀ m, CD.q (torsorRadiusCoord p CD.zc.C CD.P.J CD.P.numUnmatched m) = Ideal.Quotient.mk _ (CD.xbD (CD.radiusCoordIndex m))) ∧
    (∀ k, Ideal.Quotient.mk (Ideal.span {CD.D.πRb}) (CD.φb k) =
      Ideal.Quotient.mk _ (CD.xbD (CD.P.σ.symm (Sum.inr (Sum.inr (Sum.inr k)))))) ∧
    ∀ l, ∃ g, (CD.xbD l : TD.Kb) ∈ TD.T.Fb.G.pc g

def TiltChartCoordsEtaleSeparating (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [CharP kb p] : Prop :=
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} (FV : EquivariantBoundaryVariety Λ KV j)
    (TD : TiltProductData Vp Λ kb red KV t j FV) (ek : IsSurjectiveReductionWithKernel p red t) (CD : TiltChart TD ek),
    MixedCoordsIsPBasisOfChart CD.D.Rb CD.mixedCoord ∧ MixedCoordsIsPBasis kb CD.mixedCoord

def TiltChartFractionsOfTorsorImage (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] : Prop :=
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} (FV : EquivariantBoundaryVariety Λ KV j)
    (TD : TiltProductData Vp Λ kb red KV t j FV) (ek : IsSurjectiveReductionWithKernel p red t) (CD : TiltChart TD ek),
    ∀ f : CD.D.Rb, ∃ u w : CD.D.Rb, IsUnit (Ideal.Quotient.mk (Ideal.span {CD.D.πRb}) w) ∧
      Ideal.Quotient.mk (Ideal.span {CD.D.πRb}) (f * w) = Ideal.Quotient.mk _ u ∧
      Ideal.Quotient.mk (Ideal.span {CD.D.πRb}) u ∈
        Algebra.adjoin kb (Set.range CD.q ∪ Set.range (fun k => Ideal.Quotient.mk _ (CD.xbD (CD.P.σ.symm (Sum.inr (Sum.inr (Sum.inr k))))))) ∧
      Ideal.Quotient.mk (Ideal.span {CD.D.πRb}) w ∈
        Algebra.adjoin kb (Set.range CD.q ∪ Set.range (fun k => Ideal.Quotient.mk _ (CD.xbD (CD.P.σ.symm (Sum.inr (Sum.inr (Sum.inr k)))))))

def TiltChartDimsEqOfCenterRank (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] : Prop :=
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {KV : Type u} [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (FV : EquivariantBoundaryVariety Λ KV j)
    (TD : TiltProductData Vp Λ kb red KV t j FV) (ek : IsSurjectiveReductionWithKernel p red t), ExistsWittBase p red t → FV.p = p → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters FV t →
    ChartDimAddPDegreeEqOnCenter Λ → ∀ CD CD' : TiltChart TD ek, CD.zc.n = CD'.zc.n ∧ CD.P.e = CD'.P.e

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
