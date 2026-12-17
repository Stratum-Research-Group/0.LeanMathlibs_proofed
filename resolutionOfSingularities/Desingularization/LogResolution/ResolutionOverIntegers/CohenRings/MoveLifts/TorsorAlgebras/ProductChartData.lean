import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.LinkedChartProductData
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def ExistsPurelyTranscendentExtension : Prop := ∀ (kb Kb : Type u) [Field kb] [Field Kb] [Algebra kb Kb] (N1 : ℕ),
  ∃ (KY : Type u) (_ : Field KY) (_ : Algebra kb KY) (ib : Kb →ₐ[kb] KY) (β : Fin N1 → KY),
    AlgebraicIndependent ib.fieldRange β ∧ IntermediateField.adjoin kb (Set.range ib ∪ Set.range β) = ⊤

def ExistsUnimodularBlockMatrix : Prop := ∀ (m nB N1 : ℕ) (n : Fin m → ℕ) (hn : ∀ a, n a = nB) (eβ : (Σ a : Fin m, Fin (n a)) ≃ Fin N1)
  (R : Fin m → Type u) [∀ a, CommRing (R a)] (r : ∀ a' a, Matrix (Fin (n a')) (Fin (n a)) (R a')), 0 < m →
  (∀ a, ∃ x : R a, IsUnit x ∧ r a a = x • (1 : Matrix _ _ (R a))) →
  ∃ (bix0 : Fin nB → Fin N1) (G : ∀ a, Matrix (Fin N1) (Fin N1) (R a)), Function.Injective bix0 ∧
    ∀ a, IsUnit (G a).det ∧
      (∀ c b', G a (bix0 c) b' = r a (eβ.symm b').1 (Fin.cast (hn a).symm c) (eβ.symm b').2) ∧
      ∀ b, b ∉ Set.range bix0 → ∃ b₀, ∀ b', G a b b' = if b' = b₀ then 1 else 0

section
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb]
  {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV] [Algebra K₀ KV]
  [IsScalarTower Λ K₀ KV] {l : ℕ} {FV : EquivariantBoundaryVariety Λ KV l}
  {TD : TiltProductData Vp Λ kb red KV t l FV} {ek : IsSurjectiveReductionWithKernel p red t} {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ}
  {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV} {V : PointSpace Λ KV} {KY : Type u} [Field KY] [Algebra kb KY]

def LinkedChart.HasWeight (L : LinkedChart TD ek F₀ N X' V) {N1 : ℕ} (wβ : Fin N1 → Fin (l + TD.r) → ℤ) (w : Fin (l + TD.r) → ℤ)
    (P : MvPolynomial (Fin N1) L.doubleChart.D.Rb) : Prop :=
  ∀ d ∈ P.support, ∃ w', ((P.coeff d : L.doubleChart.D.Rb) : TD.Kb) ∈ TD.T.Fb.G.pc w' ∧ w' + ∑ b, d b • wβ b = w

noncomputable def LinkedChart.evalAt (L : LinkedChart TD ek F₀ N X' V) (ib : TD.Kb →ₐ[kb] KY) {N1 : ℕ} (β : Fin N1 → KY)
    (P : MvPolynomial (Fin N1) L.doubleChart.D.Rb) : KY :=
  MvPolynomial.aeval β (MvPolynomial.map (ib.toRingHom.comp L.doubleChart.D.Rb.val.toRingHom) P)

noncomputable def LinkedChart.productCoord (L : LinkedChart TD ek F₀ N X' V) (ib : TD.Kb →ₐ[kb] KY) {N1 : ℕ} (β : Fin N1 → KY)
    (G : Matrix (Fin N1) (Fin N1) L.doubleChart.D.Rb) : Fin (L.doubleChart.P.e + N1) → KY :=
  Fin.append (fun k => ib (L.doubleChart.unitCoord k)) (fun b => ∑ b', ib (G b b' : TD.Kb) * β b')

set_option genInjectivity false in
set_option genSizeOf false in
set_option maxHeartbeats 800000 in
structure ProductChartData (L : LinkedChart TD ek F₀ N X' V) (ib : TD.Kb →ₐ[kb] KY) {N1 : ℕ} (β : Fin N1 → KY)
    (wβ : Fin N1 → Fin (l + TD.r) → ℤ) (G : Matrix (Fin N1) (Fin N1) L.doubleChart.D.Rb) (bx : Fin L.tauData.cB.n → Fin N1)
    (τ : ZeroSectionNbhdMap L.CoordAlgebra L.tauData.cB.n) where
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
  sepA : MixedCoordsIsPBasis kb (⟨L.doubleChart.zc.n, L.doubleChart.P.e + N1, fun k => ib (TD.tiltCoord k), fun i => ib (L.doubleChart.radiusCoord i), L.productCoord ib β G⟩ :
    MixedCoordinates KY TD.r)
  sepB : MixedCoordsIsPBasis kb (⟨L.doubleChart.zc.n, L.doubleChart.P.e + N1, fun k => ib (TD.tiltCoord k), fun i => (θB i : KY), L.productCoord ib β G⟩ :
    MixedCoordinates KY TD.r)
  etA : MixedCoordsIsPBasisOfChart A (⟨L.doubleChart.zc.n, L.doubleChart.P.e + N1, fun k => ib (TD.tiltCoord k), fun i => ib (L.doubleChart.radiusCoord i), L.productCoord ib β G⟩ :
    MixedCoordinates KY TD.r)
  etB : MixedCoordsIsPBasisOfChart A (⟨L.doubleChart.zc.n, L.doubleChart.P.e + N1, fun k => ib (TD.tiltCoord k), fun i => (θB i : KY), L.productCoord ib β G⟩ :
    MixedCoordinates KY TD.r)
  lc1 : ∀ f : A ⧸ Ideal.span {πA}, ∃ v w, IsUnit w ∧ f * w = v ∧
    v ∈ Algebra.adjoin kb (Set.range s ∪ {y | ∃ b, ∃ x : A, (x : KY) = L.productCoord ib β G b ∧ y = Ideal.Quotient.mk _ x}) ∧
    w ∈ Algebra.adjoin kb (Set.range s ∪ {y | ∃ b, ∃ x : A, (x : KY) = L.productCoord ib β G b ∧ y = Ideal.Quotient.mk _ x})
end

section
variable (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]

def ProductChartDataExists [Desingularization.LogResolution.FFiniteCharPos kb] : Prop :=
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV] [Algebra K₀ KV]
    [IsScalarTower Λ K₀ KV] {l : ℕ} (FV : EquivariantBoundaryVariety Λ KV l) (TD : TiltProductData Vp Λ kb red KV t l FV) (ek : IsSurjectiveReductionWithKernel p red t)
    (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t) (N : ℕ) (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV) (V : PointSpace Λ KV) (L : LinkedChart TD ek F₀ N X' V)
    (KY : Type u) [Field KY] [Algebra kb KY] (ib : TD.Kb →ₐ[kb] KY) (N1 : ℕ) (β : Fin N1 → KY)
    (wβ : Fin N1 → Fin (l + TD.r) → ℤ) (G : Matrix (Fin N1) (Fin N1) L.doubleChart.D.Rb) (bx : Fin L.tauData.cB.n → Fin N1)
    (τ : ZeroSectionNbhdMap L.CoordAlgebra L.tauData.cB.n),
    1 ≤ N → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters FV t → FV.p = p → FV.G = X'.F.G → ExistsWittBase p red t →
    AlgebraicIndependent ib.fieldRange β → IntermediateField.adjoin kb (Set.range ib ∪ Set.range β) = ⊤ →
    DenominatorHasWeightZero p L.tauData.toNaturalChartAtPoint → (∃ w, (L.doubleChart.g : TD.Kh) ∈ TD.T.F.G.pc w ∧ (L.doubleChart.hb : TD.Kb) ∈ TD.T.Fb.G.pc w) →
    L.IsDescendedZeroSectionNbhdMap τ → IsIdentityOnZeroSection τ → IsAdditiveInFiberCoords τ →
    (∀ k, τ.tau (torsorCoord p L.doubleChart.zc.C L.doubleChart.P.J L.doubleChart.P.componentLabel k) = τ.baseMap (torsorCoord p L.doubleChart.zc.C L.doubleChart.P.J L.doubleChart.P.componentLabel k)) →
    (∀ c, τ.tau (residueFieldToTorsorAlgebraOfChart p ek L.doubleChart.kap L.doubleChart.P.J L.doubleChart.P.numUnmatched c) = τ.baseMap (residueFieldToTorsorAlgebraOfChart p ek L.doubleChart.kap L.doubleChart.P.J L.doubleChart.P.numUnmatched c)) →
    IsUnit G.det → (∀ b, ∃ w, ∀ b', (G b b' : TD.Kb) ∈ TD.T.Fb.G.pc (w - wβ b')) →
    (∀ c b', (G (bx c) b' : TD.Kb) ∈ TD.T.Fb.G.pc (-wβ b')) →
    Nonempty (ProductChartData L ib β wβ G bx τ)

def TiltCoordPrimeOrUnitOnProductChart : Prop :=
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {KV : Type u} [Field KV] [Algebra Λ KV] {l : ℕ} (FV : EquivariantBoundaryVariety Λ KV l)
    (TD : TiltProductData Vp Λ kb red KV t l FV) (ek : IsSurjectiveReductionWithKernel p red t) (CD : TiltChart TD ek) (KY : Type u) [Field KY]
    [Algebra kb KY] (ib : TD.Kb →ₐ[kb] KY) (N1 : ℕ) (β : Fin N1 → KY) (h : KY),
    AlgebraicIndependent ib.fieldRange β → h ≠ 0 →
    h ∈ Algebra.adjoin kb ((ib '' (CD.D.Rb : Set TD.Kb)) ∪ Set.range β) →
    ∀ R ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (productChart ib β CD.D.Rb h), ∀ k,
      ∃ hk : ib (TD.tiltCoord k) ∈ R, Prime (⟨_, hk⟩ : R) ∨ IsUnit (⟨_, hk⟩ : R)

def ExistsFrameOnProductCharts [Desingularization.LogResolution.FFiniteCharPos kb] : Prop :=
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {KV : Type u} [Field KV] [Algebra Λ KV] {l : ℕ} (FV : EquivariantBoundaryVariety Λ KV l)
    (TD : TiltProductData Vp Λ kb red KV t l FV) (ek : IsSurjectiveReductionWithKernel p red t) (m : ℕ) (CD : Fin m → TiltChart TD ek) (KY : Type u)
    [Field KY] [Algebra kb KY] (ib : TD.Kb →ₐ[kb] KY) (N1 : ℕ) (β : Fin N1 → KY) (wβ : Fin N1 → Fin (l + TD.r) → ℤ)
    (H : ∀ a, MvPolynomial (Fin N1) (CD a).D.Rb) (A : Fin m → Subalgebra kb KY), 0 < m →
    AlgebraicIndependent ib.fieldRange β → IntermediateField.adjoin kb (Set.range ib ∪ Set.range β) = ⊤ →
    (∀ a, H a ≠ 0) →
    (∀ a, ∀ d ∈ (H a).support, ∃ w', (((H a).coeff d : (CD a).D.Rb) : TD.Kb) ∈ TD.T.Fb.G.pc w' ∧ w' + ∑ b, d b • wβ b = 0) →
    (∀ a, A a = productChart ib β (CD a).D.Rb
      (MvPolynomial.aeval β (MvPolynomial.map (ib.toRingHom.comp (CD a).D.Rb.val.toRingHom) (H a)))) →
    ∃ FY : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.TorusVarietyWithBoundary kb KY (l + TD.r), FY.X = (⋃ a, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (A a)) ∧
      (∀ w (f : TD.Kb), f ∈ TD.T.Fb.G.pc w → ib f ∈ FY.G.pc w) ∧ (∀ b, β b ∈ FY.G.pc (wβ b)) ∧
      (∀ R ∈ FY.X, FY.π R = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn R {ib (∏ k, TD.tiltCoord k ^ TD.α k)}) ∧
      ∀ a, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart (A a) ∧ FY.G.IsGradedSubalgebra (A a)

def BaseChartMeetsBoundary : Prop :=
  ∀ {mt : ℕ} (t : Fin mt → Λ) {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV] [Algebra K₀ KV] [IsScalarTower Λ K₀ KV]
    {l : ℕ} (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t) (N : ℕ) (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV) (V : PointSpace Λ KV) (R : Subalgebra Λ KV)
    (D : GradedChartAtPoint p F₀ X' V R), StandingHypotheses p F₀ X' V Vp N → (1 : KV) ∉ pullback X'.F.X X'.F.π R →
    ∃ RB ∈ spec D.cB.A, (1 : K₀) ∉ F₀.π RB

def ProductAtlasExistsOfBaseMeetsBoundary [Desingularization.LogResolution.FFiniteCharPos kb] : Prop :=
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [FaithfulSMul Λ K₀] [Field KV] [Algebra Λ KV]
    [FaithfulSMul Λ KV] [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {l : ℕ} (FV : EquivariantBoundaryVariety Λ KV l)
    (TD : TiltProductData Vp Λ kb red KV t l FV) (ek : IsSurjectiveReductionWithKernel p red t) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t) (N : ℕ)
    (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV) (V : PointSpace Λ KV) (r₀ : ℕ) (γ : Fin TD.r → ℕ),
    1 ≤ N → MonicPolynomialsHaveRoots Vp → ExistsWittBase p red t → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters FV t → FV.X = V → FV.G = X'.F.G →
    FV.π = pullback X'.F.X X'.F.π → FV.p = p → F₀.p = p → ExistsWittBase p red t →
    (∀ k, TD.α k = r₀ * γ k) → ∀ (m : ℕ) (L : Fin m → LinkedChart TD ek F₀ N X' V), IsAdmissibleLinkedFamily L →
    (∀ a, ∃ RB ∈ spec (L a).tauData.cB.A, (1 : K₀) ∉ F₀.π RB) →
    ∀ (r : ∀ a' a, Matrix (Fin (L a').tauData.cB.n) (Fin (L a).tauData.cB.n) (L a').doubleChart.D.Rb) (M'' : ℕ), IsTransitionMatrixFamily L r M'' →
    ∃ (KY : Type u) (_ : Field KY) (_ : Algebra kb KY) (Y : LinkedChartProductData TD ek F₀ N X' V r₀ KY), Y.γ = γ

def ProductAtlasExistsOfIngredients [Desingularization.LogResolution.FFiniteCharPos kb] : Prop :=
  ExistsPurelyTranscendentExtension.{u} → ExistsUnimodularBlockMatrix.{u} → ExistsDescendedZeroSectionNbhdMap Vp Λ kb → LiftTransferOfMonomialChart Vp Λ kb → ProductChartDataExists Vp Λ kb → TiltCoordPrimeOrUnitOnProductChart Vp Λ kb → ExistsFrameOnProductCharts Vp Λ kb →
  TiltChartCoordinatesCompatible Vp Λ kb → TiltChartDimsEqOfCenterRank Vp Λ kb → ChartDimAddPDegreeEqOnCenter Λ → ProductAtlasExistsOfBaseMeetsBoundary Vp Λ kb
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions
