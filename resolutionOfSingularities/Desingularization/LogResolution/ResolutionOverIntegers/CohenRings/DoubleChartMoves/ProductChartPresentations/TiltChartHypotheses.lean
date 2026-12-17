import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.ProductChartPresentations.ChartPackageData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.ProductChartPresentations.GradedSectionHypotheses
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb]
  {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV]
  [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {l : ℕ} {FV : EquivariantBoundaryVariety Λ KV l}
  {TD : TiltProductData Vp Λ kb red KV t l FV} {ek : IsSurjectiveReductionWithKernel p red t} {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ}
  {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV} {V : PointSpace Λ KV}

def tiltChartPiece (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) (w : Fin (l + TD.r) → ℤ) : Set L.doubleChart.D.Rb :=
  {x | (x : TD.Kb) ∈ TD.T.Fb.G.pc w}
end

section
variable (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]

def ExistsGradingOfChartAlgebra : Prop :=
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV]
    [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {l : ℕ} (FV : EquivariantBoundaryVariety Λ KV l) (TD : TiltProductData Vp Λ kb red KV t l FV)
    (ek : IsSurjectiveReductionWithKernel p red t) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t) (N : ℕ) (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV) (V : PointSpace Λ KV)
    (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) (τ : Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood.ZeroSectionNbhdMap L.CoordAlgebra L.tauData.cB.n),
    1 ≤ N → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters FV t → FV.p = p → FV.G = X'.F.G → ExistsWittBase p red t →
    DenominatorHasWeightZero p L.tauData.toNaturalChartAtPoint → (∃ w, (L.doubleChart.g : TD.Kh) ∈ TD.T.F.G.pc w ∧ (L.doubleChart.hb : TD.Kb) ∈ TD.T.Fb.G.pc w) →
    L.IsDescendedZeroSectionNbhdMap τ → Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood.IsIdentityOnZeroSection τ → Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood.IsAdditiveInFiberCoords τ →
    ∃ (pcE : (Fin (l + TD.r) → ℤ) → Set L.CoordAlgebra) (h' : MvPolynomial (Fin L.tauData.cB.n) L.CoordAlgebra),
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.IsGradingBySubsets (tiltChartPiece L) ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.IsGradingBySubsets pcE ∧
      (∀ w, ∀ x ∈ pcE w, ∃ xb ∈ tiltChartPiece L w, L.doubleChart.q x = Ideal.Quotient.mk _ xb) ∧
      (∀ d, τ.h.coeff d ∈ pcE 0) ∧
      (∀ w, ∀ x ∈ pcE w, ∃ (k : ℕ) (Nn : MvPolynomial (Fin L.tauData.cB.n) L.CoordAlgebra), (∀ d, Nn.coeff d ∈ pcE w) ∧
        τ.tau x * algebraMap _ _ τ.h ^ k = algebraMap _ _ Nn) ∧
      MvPolynomial.constantCoeff h' = 1 ∧ (∀ d, h'.coeff d ∈ pcE 0) ∧ ExistsSignInvolution τ h' ∧
      ∀ i, ∃ w, torsorRadiusCoord p L.doubleChart.zc.C L.doubleChart.P.J L.doubleChart.P.numUnmatched i ∈ pcE w

def TiltChartIsFGWithFractionField : Prop :=
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {KV : Type u} [Field KV] [Algebra Λ KV] {l : ℕ} (FV : EquivariantBoundaryVariety Λ KV l)
    (TD : TiltProductData Vp Λ kb red KV t l FV) (ek : IsSurjectiveReductionWithKernel p red t) (CD : TiltChart TD ek),
    ExistsWittBase p red t → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters FV t →
    CD.D.Rb.FG ∧ ∀ x : TD.Kb, ∃ a ∈ CD.D.Rb, ∃ b ∈ CD.D.Rb, b ≠ 0 ∧ x = a / b

def ExistsWeightZeroUnramifiedLocalization : Prop :=
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV]
    [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {l : ℕ} (FV : EquivariantBoundaryVariety Λ KV l) (TD : TiltProductData Vp Λ kb red KV t l FV)
    (ek : IsSurjectiveReductionWithKernel p red t) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t) (N : ℕ) (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV) (V : PointSpace Λ KV)
    (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) (KY : Type u) [Field KY] [Algebra kb KY] (ib : TD.Kb →ₐ[kb] KY) (N1 : ℕ)
    (β : Fin N1 → KY) (wβ : Fin N1 → Fin (l + TD.r) → ℤ) (G : Matrix (Fin N1) (Fin N1) L.doubleChart.D.Rb)
    (bx : Fin L.tauData.cB.n → Fin N1) (τ : Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood.ZeroSectionNbhdMap L.CoordAlgebra L.tauData.cB.n) (H₁ : MvPolynomial (Fin N1) L.doubleChart.D.Rb)
    (πA : productChart ib β L.doubleChart.D.Rb (L.evalAt ib β H₁))
    (s : L.CoordAlgebra →+* productChart ib β L.doubleChart.D.Rb (L.evalAt ib β H₁) ⧸ Ideal.span {πA})
    (sb sb' : Localization.Away τ.h →+* productChart ib β L.doubleChart.D.Rb (L.evalAt ib β H₁) ⧸ Ideal.span {πA})
    (θB : Fin L.doubleChart.zc.n → productChart ib β L.doubleChart.D.Rb (L.evalAt ib β H₁))
    (zB : Fin TD.r ⊕ Fin L.doubleChart.zc.n ⊕ Fin (L.doubleChart.P.e + N1) → productChart ib β L.doubleChart.D.Rb (L.evalAt ib β H₁)),
    ProductChartIsFGWithFractionField.{u} → TiltChartIsFGWithFractionField Vp Λ kb → LocalCoordinatesGenerate Vp Λ kb → ChartCoordsArePBasis Vp Λ kb →
    1 ≤ N → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters FV t → FV.p = p → FV.G = X'.F.G → ExistsWittBase p red t →
    AlgebraicIndependent ib.fieldRange β → IntermediateField.adjoin kb (Set.range ib ∪ Set.range β) = ⊤ →
    L.IsDescendedZeroSectionNbhdMap τ → (∀ k, τ.tau (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.torsorCoord p L.doubleChart.zc.C L.doubleChart.P.J L.doubleChart.P.componentLabel k) = τ.baseMap (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.torsorCoord p L.doubleChart.zc.C L.doubleChart.P.J L.doubleChart.P.componentLabel k)) →
    (∀ c, τ.tau (residueFieldToTorsorAlgebraOfChart p ek L.doubleChart.kap L.doubleChart.P.J L.doubleChart.P.numUnmatched c) = τ.baseMap (residueFieldToTorsorAlgebraOfChart p ek L.doubleChart.kap L.doubleChart.P.J L.doubleChart.P.numUnmatched c)) →
    IsUnit G.det → (∀ b, ∃ w, ∀ b', (G b b' : TD.Kb) ∈ TD.T.Fb.G.pc (w - wβ b')) →
    (∀ c b', (G (bx c) b' : TD.Kb) ∈ TD.T.Fb.G.pc (-wβ b')) →
    MvPolynomial.constantCoeff H₁ = 1 → L.HasWeight wβ 0 H₁ → (πA : KY) = ib (L.doubleChart.D.πRb : TD.Kb) →
    (∀ e (x : L.doubleChart.D.Rb) (y : productChart ib β L.doubleChart.D.Rb (L.evalAt ib β H₁)), (y : KY) = ib (x : TD.Kb) →
      Ideal.Quotient.mk _ x = L.doubleChart.q e → s e = Ideal.Quotient.mk _ y) →
    sb.comp τ.baseMap = s →
    (∀ c (y : productChart ib β L.doubleChart.D.Rb (L.evalAt ib β H₁)), (y : KY) = ∑ b', ib (G (bx c) b' : TD.Kb) * β b' →
      sb (τ.fiberCoord c) = Ideal.Quotient.mk _ y) →
    sb'.comp τ.baseMap = sb.comp τ.tau → (∀ c, sb' (τ.fiberCoord c) = -sb (τ.fiberCoord c)) → sb'.comp τ.tau = s →
    (∀ i, Ideal.Quotient.mk _ (θB i) = sb (τ.tau (torsorRadiusCoord p L.doubleChart.zc.C L.doubleChart.P.J L.doubleChart.P.numUnmatched i))) →
    (∀ i, ∃ (w : Fin (l + TD.r) → ℤ) (k : ℕ) (P : MvPolynomial (Fin N1) L.doubleChart.D.Rb), L.HasWeight wβ w P ∧
      (θB i : KY) * L.evalAt ib β H₁ ^ k = L.evalAt ib β P) →
    (∀ a, (zB a : KY) = (mixedCoordinates L ib β G (fun i => (θB i : KY))).allCoords a) →
    ∃ (F : MvPolynomial (Fin N1) L.doubleChart.D.Rb) (k : ℕ) (f : productChart ib β L.doubleChart.D.Rb (L.evalAt ib β H₁)),
      F ≠ 0 ∧ L.HasWeight wβ 0 F ∧ (f : KY) * L.evalAt ib β H₁ ^ k = L.evalAt ib β F ∧ f - 1 ∈ Ideal.span {πA} ∧
      ((algebraMap _ (Localization.Away f)).comp (MvPolynomial.aeval (R := ℤ) zB).toRingHom).FormallyUnramified

def CoordinatesMemProductChart : Prop :=
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV]
    [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {l : ℕ} (FV : EquivariantBoundaryVariety Λ KV l) (TD : TiltProductData Vp Λ kb red KV t l FV)
    (ek : IsSurjectiveReductionWithKernel p red t) (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t) (N : ℕ) (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV) (V : PointSpace Λ KV)
    (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChart TD ek F₀ N X' V) (KY : Type u) [Field KY] [Algebra kb KY] (ib : TD.Kb →ₐ[kb] KY) (N1 : ℕ)
    (β : Fin N1 → KY) (G : Matrix (Fin N1) (Fin N1) L.doubleChart.D.Rb) (h : MvPolynomial (Fin N1) L.doubleChart.D.Rb)
    (θ : Fin L.doubleChart.zc.n → productChart ib β L.doubleChart.D.Rb (L.evalAt ib β h)),
    ExistsWittBase p red t →
    ∀ a, (mixedCoordinates L ib β G (fun i => (θ i : KY))).allCoords a ∈ productChart ib β L.doubleChart.D.Rb (L.evalAt ib β h)
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ProductChartStructure
