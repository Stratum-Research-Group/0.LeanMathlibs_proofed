import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.ProductChartData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.EvaluationModUniformizer
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedTaylorPresentation
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def PBasisOfFormallyUnramified : Prop := ∀ (kb KY : Type u) [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb] [Field KY] [Algebra kb KY] {r : ℕ}
  (A : Subalgebra kb KY) (C C' : MixedCoordinates KY r) (hC : ∀ a, C.allCoords a ∈ A), C'.m = C.m → C'.e = C.e → MixedCoordsIsPBasis kb C' →
  A.FG → (∀ x : KY, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) →
  (MvPolynomial.aeval (R := ℤ) (fun a => (⟨C.allCoords a, hC a⟩ : A))).toRingHom.FormallyUnramified →
  MixedCoordsIsPBasis kb C ∧ MixedCoordsIsPBasisOfChart A C

section
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb]
  {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV]
  [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {l : ℕ} {FV : EquivariantBoundaryVariety Λ KV l}
  {TD : TiltProductData Vp Λ kb red KV t l FV} {ek : IsSurjectiveReductionWithKernel p red t} {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ}
  {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV} {V : PointSpace Λ KV} {KY : Type u} [Field KY] [Algebra kb KY]

noncomputable def mixedCoordinates (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) (ib : TD.Kb →ₐ[kb] KY) {N1 : ℕ} (β : Fin N1 → KY)
    (G : Matrix (Fin N1) (Fin N1) L.doubleChart.D.Rb) (θ : Fin L.doubleChart.zc.n → KY) : MixedCoordinates KY TD.r :=
  ⟨L.doubleChart.zc.n, L.doubleChart.P.e + N1, fun k => ib (TD.tiltCoord k), θ, L.productCoord ib β G⟩

def LocalCoordinatesGenerateAt (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) (ib : TD.Kb →ₐ[kb] KY) {N1 : ℕ} (β : Fin N1 → KY)
    (G : Matrix (Fin N1) (Fin N1) L.doubleChart.D.Rb) : Prop :=
  ∀ (h : MvPolynomial (Fin N1) L.doubleChart.D.Rb) (A : Subalgebra kb KY) (hRb : ∀ x : L.doubleChart.D.Rb, ib (x : TD.Kb) ∈ A) (πA : A)
    (s : L.CoordAlgebra →+* A ⧸ Ideal.span {πA}),
    AlgebraicIndependent ib.fieldRange β → h ≠ 0 → IsUnit G.det → A = productChart ib β L.doubleChart.D.Rb (L.evalAt ib β h) →
    (πA : KY) = ib (L.doubleChart.D.πRb : TD.Kb) →
    (∀ e (x : L.doubleChart.D.Rb), Ideal.Quotient.mk _ x = L.doubleChart.q e → s e = Ideal.Quotient.mk _ ⟨ib (x : TD.Kb), hRb x⟩) →
    ∀ f : A ⧸ Ideal.span {πA}, ∃ v w, IsUnit w ∧ f * w = v ∧
      v ∈ Algebra.adjoin kb (Set.range s ∪ {y | ∃ b, ∃ x : A, (x : KY) = L.productCoord ib β G b ∧ y = Ideal.Quotient.mk _ x}) ∧
      w ∈ Algebra.adjoin kb (Set.range s ∪ {y | ∃ b, ∃ x : A, (x : KY) = L.productCoord ib β G b ∧ y = Ideal.Quotient.mk _ x})

def ChartCoordsArePBasisAt (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) (ib : TD.Kb →ₐ[kb] KY) {N1 : ℕ} (β : Fin N1 → KY)
    (G : Matrix (Fin N1) (Fin N1) L.doubleChart.D.Rb) : Prop :=
  ∀ (h : MvPolynomial (Fin N1) L.doubleChart.D.Rb),
    AlgebraicIndependent ib.fieldRange β → IntermediateField.adjoin kb (Set.range ib ∪ Set.range β) = ⊤ → h ≠ 0 →
    IsUnit G.det →
    MixedCoordsIsPBasis kb (mixedCoordinates L ib β G (fun i => ib (L.doubleChart.radiusCoord i))) ∧
      MixedCoordsIsPBasisOfChart (productChart ib β L.doubleChart.D.Rb (L.evalAt ib β h)) (mixedCoordinates L ib β G (fun i => ib (L.doubleChart.radiusCoord i)))

set_option genInjectivity false in
set_option genSizeOf false in
structure ChartPackageData (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) (ib : TD.Kb →ₐ[kb] KY) {N1 : ℕ} (β : Fin N1 → KY)
    (wβ : Fin N1 → Fin (l + TD.r) → ℤ) (G : Matrix (Fin N1) (Fin N1) L.doubleChart.D.Rb) (bx : Fin L.tauData.cB.n → Fin N1)
    (τ : Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood.ZeroSectionNbhdMap L.CoordAlgebra L.tauData.cB.n) where
  H : MvPolynomial (Fin N1) L.doubleChart.D.Rb
  Hne : H ≠ 0
  H0 : ∃ c, MvPolynomial.constantCoeff H = 1 + L.doubleChart.D.πRb * c
  Hwt : L.HasWeight wβ 0 H
  A : Subalgebra kb KY
  A_eq : A = productChart ib β L.doubleChart.D.Rb (L.evalAt ib β H)
  hRb : ∀ x : L.doubleChart.D.Rb, ib (x : TD.Kb) ∈ A
  πA : A
  hπA : (πA : KY) = ib (L.doubleChart.D.πRb : TD.Kb)
  bY : Fin L.tauData.cB.n → A
  hbY : ∀ c, (bY c : KY) = ∑ b', ib (G (bx c) b' : TD.Kb) * β b'
  s : L.CoordAlgebra →+* A ⧸ Ideal.span {πA}
  hs : ∀ e (x : L.doubleChart.D.Rb), Ideal.Quotient.mk _ x = L.doubleChart.q e → s e = Ideal.Quotient.mk _ ⟨ib (x : TD.Kb), hRb x⟩
  sb : Localization.Away τ.h →+* A ⧸ Ideal.span {πA}
  sb' : Localization.Away τ.h →+* A ⧸ Ideal.span {πA}
  sb_s : sb.comp τ.baseMap = s
  sb_b : ∀ c, sb (τ.fiberCoord c) = Ideal.Quotient.mk _ (bY c)
  sb'_t : sb'.comp τ.baseMap = sb.comp τ.tau
  sb'_b : ∀ c, sb' (τ.fiberCoord c) = -Ideal.Quotient.mk _ (bY c)
  θB : Fin L.doubleChart.zc.n → A
  hθB : ∀ i, Ideal.Quotient.mk _ (θB i) = sb (τ.tau (torsorRadiusCoord p L.doubleChart.zc.C L.doubleChart.P.J L.doubleChart.P.numUnmatched i))
  θBwt : ∀ i, ∃ (w : Fin (l + TD.r) → ℤ) (k : ℕ) (P : MvPolynomial (Fin N1) L.doubleChart.D.Rb), L.HasWeight wβ w P ∧
    (θB i : KY) * L.evalAt ib β H ^ k = L.evalAt ib β P
  zB : Fin TD.r ⊕ Fin L.doubleChart.zc.n ⊕ Fin (L.doubleChart.P.e + N1) → A
  hzB : ∀ a, (zB a : KY) = (mixedCoordinates L ib β G (fun i => (θB i : KY))).allCoords a
  unr : (MvPolynomial.aeval (R := ℤ) zB).toRingHom.FormallyUnramified
  fg : A.FG
  frac : ∀ x : KY, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b
end

section
variable (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]

def LocalCoordinatesGenerate : Prop :=
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV]
    [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {l : ℕ} (FV : EquivariantBoundaryVariety Λ KV l) (TD : TiltProductData Vp Λ kb red KV t l FV)
    (ek : IsSurjectiveReductionWithKernel p red t) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t) (N : ℕ) (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV) (V : PointSpace Λ KV)
    (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) (KY : Type u) [Field KY] [Algebra kb KY] (ib : TD.Kb →ₐ[kb] KY) (N1 : ℕ)
    (β : Fin N1 → KY) (G : Matrix (Fin N1) (Fin N1) L.doubleChart.D.Rb), LocalCoordinatesGenerateAt L ib β G

def ChartCoordsArePBasis : Prop :=
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV]
    [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {l : ℕ} (FV : EquivariantBoundaryVariety Λ KV l) (TD : TiltProductData Vp Λ kb red KV t l FV)
    (ek : IsSurjectiveReductionWithKernel p red t) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t) (N : ℕ) (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV) (V : PointSpace Λ KV)
    (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) (KY : Type u) [Field KY] [Algebra kb KY] (ib : TD.Kb →ₐ[kb] KY) (N1 : ℕ)
    (β : Fin N1 → KY) (G : Matrix (Fin N1) (Fin N1) L.doubleChart.D.Rb), ChartCoordsArePBasisAt L ib β G

def ExistsChartPackageData [Desingularization.LogResolution.FFiniteCharPos kb] : Prop :=
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV]
    [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {l : ℕ} (FV : EquivariantBoundaryVariety Λ KV l) (TD : TiltProductData Vp Λ kb red KV t l FV)
    (ek : IsSurjectiveReductionWithKernel p red t) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t) (N : ℕ) (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV) (V : PointSpace Λ KV)
    (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) (KY : Type u) [Field KY] [Algebra kb KY] (ib : TD.Kb →ₐ[kb] KY) (N1 : ℕ)
    (β : Fin N1 → KY) (wβ : Fin N1 → Fin (l + TD.r) → ℤ) (G : Matrix (Fin N1) (Fin N1) L.doubleChart.D.Rb)
    (bx : Fin L.tauData.cB.n → Fin N1) (τ : Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood.ZeroSectionNbhdMap L.CoordAlgebra L.tauData.cB.n),
    1 ≤ N → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters FV t → FV.p = p → FV.G = X'.F.G → ExistsWittBase p red t →
    AlgebraicIndependent ib.fieldRange β → IntermediateField.adjoin kb (Set.range ib ∪ Set.range β) = ⊤ →
    DenominatorHasWeightZero p L.tauData.toNaturalChartAtPoint → (∃ w, (L.doubleChart.g : TD.Kh) ∈ TD.T.F.G.pc w ∧ (L.doubleChart.hb : TD.Kb) ∈ TD.T.Fb.G.pc w) →
    L.IsDescendedZeroSectionNbhdMap τ → Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood.IsIdentityOnZeroSection τ → Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood.IsAdditiveInFiberCoords τ →
    (∀ k, τ.tau (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.torsorCoord p L.doubleChart.zc.C L.doubleChart.P.J L.doubleChart.P.componentLabel k) = τ.baseMap (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.torsorCoord p L.doubleChart.zc.C L.doubleChart.P.J L.doubleChart.P.componentLabel k)) →
    (∀ c, τ.tau (residueFieldToTorsorAlgebraOfChart p ek L.doubleChart.kap L.doubleChart.P.J L.doubleChart.P.numUnmatched c) = τ.baseMap (residueFieldToTorsorAlgebraOfChart p ek L.doubleChart.kap L.doubleChart.P.J L.doubleChart.P.numUnmatched c)) →
    IsUnit G.det → (∀ b, ∃ w, ∀ b', (G b b' : TD.Kb) ∈ TD.T.Fb.G.pc (w - wβ b')) →
    (∀ c b', (G (bx c) b' : TD.Kb) ∈ TD.T.Fb.G.pc (-wβ b')) →
    Nonempty (ChartPackageData L ib β wβ G bx τ)
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure
