import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.ZeroSectionNeighborhoodDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.HomogeneousChartCover
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.ProductChartsOfBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltChart
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb]
  {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV] [Algebra K₀ KV]
  [IsScalarTower Λ K₀ KV] {l : ℕ} {FV : EquivariantBoundaryVariety Λ KV l}

def IsAdmissibleLinkedFamily {TD : TiltProductData Vp Λ kb red KV t l FV} {ek : IsSurjectiveReductionWithKernel p red t} {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ}
    {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV} {V : PointSpace Λ KV} {m : ℕ} (L : Fin m → LinkedChart TD ek F₀ N X' V) : Prop :=
  (∀ a, DenominatorHasWeightZero p (L a).tauData.toNaturalChartAtPoint) ∧
  (∀ a, ∃ w, ((L a).doubleChart.g : TD.Kh) ∈ TD.T.F.G.pc w ∧ ((L a).doubleChart.hb : TD.Kb) ∈ TD.T.Fb.G.pc w) ∧
  (∀ a k (hk : k ∈ (L a).doubleChart.P.I), (L a).doubleChart.zc.C.α ((L a).doubleChart.P.μ ⟨k, hk⟩).1 = TD.α k) ∧
  (∀ Rb ∈ TD.T.Fb.X, (1 : TD.Kb) ∉ pullback TD.T.Fb.X TD.T.Fb.π Rb → ∃ a, Rb ∈ spec (L a).doubleChart.D.Rb) ∧ 0 < m

set_option genInjectivity false in
set_option genSizeOf false in
set_option maxHeartbeats 1200000 in
structure LinkedChartProductData (TD : TiltProductData Vp Λ kb red KV t l FV) (ek : IsSurjectiveReductionWithKernel p red t) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t) (N : ℕ)
    (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV) (V : PointSpace Λ KV) (r₀ : ℕ) (KY : Type u) [Field KY] [Algebra kb KY]
    extends LinkedChartGeometry TD ek F₀ N X' V KY where
  good : IsAdmissibleLinkedFamily L
  γ : Fin TD.r → ℕ
  hγ : ∀ k, TD.α k = r₀ * γ k
  (M e0 N1 nB : ℕ)
  hM : ∀ a, (L a).doubleChart.zc.n = M
  he : ∀ a, (L a).doubleChart.P.e = e0
  hnB : ∀ a, (L a).tauData.cB.n = nB
  τ : ∀ a, ZeroSectionNbhdMap (L a).CoordAlgebra (L a).tauData.cB.n
  isTau : ∀ a, (L a).IsDescendedZeroSectionNbhdMap (τ a)
  t0 : ∀ a, IsIdentityOnZeroSection (τ a)
  add : ∀ a, IsAdditiveInFiberCoords (τ a)
  expansion_fixes_monomialCoord : ∀ a k, (τ a).tau (torsorCoord p (L a).doubleChart.zc.C (L a).doubleChart.P.J (L a).doubleChart.P.componentLabel k) =
    (τ a).baseMap (torsorCoord p (L a).doubleChart.zc.C (L a).doubleChart.P.J (L a).doubleChart.P.componentLabel k)
  expansion_fixes_residueField : ∀ a, ∀ c, (τ a).tau (residueFieldToTorsorAlgebraOfChart p ek (L a).doubleChart.kap (L a).doubleChart.P.J (L a).doubleChart.P.numUnmatched c) = (τ a).baseMap (residueFieldToTorsorAlgebraOfChart p ek (L a).doubleChart.kap (L a).doubleChart.P.J (L a).doubleChart.P.numUnmatched c)
  sb : ∀ a, Localization.Away (τ a).h →+* A a ⧸ Ideal.span {πA a}
  sb' : ∀ a, Localization.Away (τ a).h →+* A a ⧸ Ideal.span {πA a}
  sb_s : ∀ a, (sb a).comp (τ a).baseMap = sE a
  sb_b : ∀ a c, sb a ((τ a).fiberCoord c) = Ideal.Quotient.mk _ (bY a c)
  sb_t : ∀ a, (sb a).comp (τ a).tau = tE a
  sb'_t : ∀ a, (sb' a).comp (τ a).baseMap = tE a
  sb'_b : ∀ a c, sb' a ((τ a).fiberCoord c) = -Ideal.Quotient.mk _ (bY a c)
  eβ : (Σ a : Fin m, Fin (L a).tauData.cB.n) ≃ Fin N1
  indep : AlgebraicIndependent ib.fieldRange (fun b => β (eβ.symm b).1 (eβ.symm b).2)
  gen : IntermediateField.adjoin kb (Set.range ib ∪ Set.range (fun b => β (eβ.symm b).1 (eβ.symm b).2)) = ⊤
  H : ∀ a, MvPolynomial (Fin N1) (L a).doubleChart.D.Rb
  A_eq : ∀ a, A a = productChart ib (fun b => β (eβ.symm b).1 (eβ.symm b).2) (L a).doubleChart.D.Rb
    (MvPolynomial.aeval (fun b => β (eβ.symm b).1 (eβ.symm b).2)
      (MvPolynomial.map (ib.toRingHom.comp (L a).doubleChart.D.Rb.val.toRingHom) (H a)))
  H0 : ∀ a, ∃ c, MvPolynomial.constantCoeff (H a) = 1 + (L a).doubleChart.D.πRb * c
  θB : Fin m → Fin M → KY
  hθB : ∀ a i, ∃ x : A a, (x : KY) = θB a i ∧
    Ideal.Quotient.mk _ x = tE a (torsorRadiusCoord p (L a).doubleChart.zc.C (L a).doubleChart.P.J (L a).doubleChart.P.numUnmatched (Fin.cast (hM a).symm i))
  ω : Fin m → Fin (e0 + N1) → KY
  ωφ : ∀ a k, ω a (Fin.castAdd N1 k) = ib ((L a).doubleChart.unitCoord (Fin.cast (he a).symm k))
  G : ∀ a, Matrix (Fin N1) (Fin N1) (L a).doubleChart.D.Rb
  Gunit : ∀ a, IsUnit (G a).det
  ωG : ∀ a b, ω a (Fin.natAdd e0 b) = ∑ b', ib (G a b b' : TD.Kb) * β (eβ.symm b').1 (eβ.symm b').2
  bix : Fin nB → Fin (e0 + N1)
  bix_inj : Function.Injective bix
  ωb : ∀ a c, ω a (bix c) = (bY a (Fin.cast (hnB a).symm c) : KY)
  FY : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.TorusVarietyWithBoundary kb KY (l + TD.r)
  FY_X : FY.X = ⋃ a, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (A a)
  FY_G : ∀ w (f : TD.Kb), f ∈ TD.T.Fb.G.pc w → ib f ∈ FY.G.pc w
  FY_β : ∀ a c, ∃ w, β a c ∈ FY.G.pc w
  FY_π : ∀ R ∈ FY.X, FY.π R = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R {ib (∏ k, TD.tiltCoord k ^ TD.α k)}
  inv : ∀ a, FY.G.IsGradedSubalgebra (A a)
  sepA : ∀ a, MixedCoordsIsPBasis kb (⟨M, e0 + N1, fun k => ib (TD.tiltCoord k),
    fun i => ib ((L a).doubleChart.radiusCoord (Fin.cast (hM a).symm i)), ω a⟩ : MixedCoordinates KY TD.r)
  sepB : ∀ a, MixedCoordsIsPBasis kb (⟨M, e0 + N1, fun k => ib (TD.tiltCoord k), θB a, ω a⟩ : MixedCoordinates KY TD.r)
  etA : ∀ a, MixedCoordsIsPBasisOfChart (A a) (⟨M, e0 + N1, fun k => ib (TD.tiltCoord k),
    fun i => ib ((L a).doubleChart.radiusCoord (Fin.cast (hM a).symm i)), ω a⟩ : MixedCoordinates KY TD.r)
  etB : ∀ a, MixedCoordsIsPBasisOfChart (A a) (⟨M, e0 + N1, fun k => ib (TD.tiltCoord k), θB a, ω a⟩ : MixedCoordinates KY TD.r)
  homA : ∀ a, MixedCoordsHomogeneous FY.G (⟨M, e0 + N1, fun k => ib (TD.tiltCoord k),
    fun i => ib ((L a).doubleChart.radiusCoord (Fin.cast (hM a).symm i)), ω a⟩ : MixedCoordinates KY TD.r)
  homB : ∀ a, MixedCoordsHomogeneous FY.G (⟨M, e0 + N1, fun k => ib (TD.tiltCoord k), θB a, ω a⟩ : MixedCoordinates KY TD.r)
  lc1 : ∀ a (f : A a ⧸ Ideal.span {πA a}), ∃ v w, IsUnit w ∧ f * w = v ∧
    v ∈ Algebra.adjoin kb (Set.range (sE a) ∪ {y | ∃ b, ∃ x : A a, (x : KY) = ω a b ∧ y = Ideal.Quotient.mk _ x}) ∧
    w ∈ Algebra.adjoin kb (Set.range (sE a) ∪ {y | ∃ b, ∃ x : A a, (x : KY) = ω a b ∧ y = Ideal.Quotient.mk _ x})

variable {TD : TiltProductData Vp Λ kb red KV t l FV} {ek : IsSurjectiveReductionWithKernel p red t} {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ}
  {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV} {V : PointSpace Λ KV} {r₀ : ℕ} {KY : Type u} [Field KY] [Algebra kb KY]

structure AtlasAgreement (Y : LinkedChartProductData TD ek F₀ N X' V r₀ KY) (At : TranslatedCoordinateAtlas Y.FY) where
  e : At.ι ≃ Fin Y.m
  hr : At.r = TD.r
  hM : At.M = Y.M
  hE : At.E = Y.e0 + Y.N1
  hr₀ : At.r₀ = r₀
  hT : At.T = Y.ib (∏ k, TD.tiltCoord k ^ Y.γ k)
  hX : ∀ k, At.X k = Y.ib (TD.tiltCoord (Fin.cast hr k))
  hA : ∀ i, (At.Y i).A = Y.A (e i)
  hθA : ∀ i m, (At.Y i).θA m = Y.ib ((Y.L (e i)).doubleChart.radiusCoord (Fin.cast (Y.hM (e i)).symm (Fin.cast hM m)))
  hθB : ∀ i m, (At.Y i).θB m = Y.θB (e i) (Fin.cast hM m)
  hω : ∀ i b, (At.Y i).ω b = Y.ω (e i) (Fin.cast hE b)
end

section
variable (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]

def ExistsTranslatedCoordinateAtlas [Desingularization.LogResolution.FFiniteCharPos kb] : Prop := ExistsOverlapLocalization.{u} p → CompatibleCompRingHom.{u} p → PowerSeriesMapExtendsToLocalization.{u} →
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV] [Algebra K₀ KV]
    [IsScalarTower Λ K₀ KV] {l : ℕ} (FV : EquivariantBoundaryVariety Λ KV l) (TD : TiltProductData Vp Λ kb red KV t l FV) (ek : IsSurjectiveReductionWithKernel p red t)
    (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t) (N : ℕ) (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV) (V : PointSpace Λ KV) (r₀ : ℕ) (KY : Type u) [Field KY]
    [Algebra kb KY] (Y : LinkedChartProductData TD ek F₀ N X' V r₀ KY), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters FV t → FV.p = p → 0 < r₀ →
    ExistsWittBase p red t → Y.toLinkedChartGeometry.CompatibleOnOverlaps Y.sE → Y.toLinkedChartGeometry.CompatibleOnOverlaps Y.tE →
    ∃ At : TranslatedCoordinateAtlas Y.FY, Nonempty (AtlasAgreement Y At)
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions
