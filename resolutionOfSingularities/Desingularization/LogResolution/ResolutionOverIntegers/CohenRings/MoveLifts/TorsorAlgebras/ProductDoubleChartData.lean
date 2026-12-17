import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TorsorAlgebra
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.GradedDoubleChartCover
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TiltProductData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.ReductionModPMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableBlowupWindow
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RationalPowerIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPairChartBasis
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuasiProjectiveSections
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorFrames
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

structure ProductDoubleChartOverData {Λ K Kh kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field Kh] [Algebra Λ Kh] [Field kb]
    [Field Kb] [Algebra kb Kb] {jj r : ℕ} (F : EquivariantBoundaryVariety Λ K jj) (FGh : TorusGrading Λ Kh (jj + r))
    (ι : K →ₐ[Λ] Kh) (X : Fin r → Kh) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ Kh kb Kb)
    (zc : ZariskiChart p (pullback F.X F.π) F.X) where
  I : Finset (Fin r)
  J : Finset (Fin zc.n)
  μ : {i // i ∈ I} ≃ {l // l ∈ J}
  e : ℕ
  lam : Fin r → D.R
  phi : Fin e → D.R
  h₀ : Kh
  hJ : J ⊆ zc.C.xs
  unitJ : ∀ l ∈ zc.C.xs, l ∉ J → ∃ u : D.R, IsUnit u ∧ (u : Kh) = ι ((zc.xA l : zc.A) : K)
  hlam : ∀ i (hi : i ∈ I), IsUnit (lam i) ∧ ι ((zc.xA (μ ⟨i, hi⟩).1 : zc.A) : K) = X i / ((lam i : D.R) : Kh) ∧
      ∃ l, ((zc.xA (μ ⟨i, hi⟩).1 : zc.A) : K) ∈ F.G.pc l ∧ ((lam i : D.R) : Kh) ∈ FGh.pc (torusWeight jj r i - extendWeight jj r l)
  unitX : ∀ i ∉ I, ∃ x : D.R, (x : Kh) = X i ∧ IsUnit x
  homphi : ∀ k, ∃ g, ((phi k : D.R) : Kh) ∈ FGh.pc g
  indep : ∀ P : MvPolynomial ({i // i ∈ I} ⊕ {i // i ∉ I} ⊕ Fin e) K,
      MvPolynomial.eval₂ ι.toRingHom (Sum.elim (fun i => ((lam i.1 : D.R) : Kh))
        (Sum.elim (fun i => X i.1) (fun k => ((phi k : D.R) : Kh)))) P = 0 → P = 0
  B₀ : Subalgebra Λ Kh
  hB₀ : B₀ = Algebra.adjoin Λ ((fun a : zc.A => ι (a : K)) '' Set.univ ∪
        {x | ∃ i ∈ I, x = (lam i : Kh) ∨ x = (lam i : Kh)⁻¹} ∪ {x | ∃ i ∉ I, x = X i ∨ x = (X i)⁻¹} ∪
        Set.range (fun k => ((phi k : D.R) : Kh)))
  h₀B : h₀ ∈ B₀
  h₀ne : h₀ ≠ 0
  hR : (D.R : Subalgebra Λ Kh) = Algebra.adjoin Λ ((B₀ : Set Kh) ∪ {h₀⁻¹})
  σ : Fin D.n ≃ Fin r ⊕ {l : Fin zc.n // l ∉ J} ⊕ {i : Fin r // i ∈ I} ⊕ Fin e
  Φ : zc.S →+* D.S
  hσX : ∀ l i, σ l = Sum.inl i → ((D.XR l : D.R) : Kh) = X i ∧ l ∈ D.C.xs
  hσy : ∀ l (l' : {l : Fin zc.n // l ∉ J}), σ l = Sum.inr (Sum.inl l') → Φ (zc.C.coord l'.1) = D.C.coord l
  hσlam : ∀ l (i : {i : Fin r // i ∈ I}), σ l = Sum.inr (Sum.inr (Sum.inl i)) →
        D.ι (lam i.1) = Ideal.Quotient.mk _ (D.C.coord l)
  hσphi : ∀ l k, σ l = Sum.inr (Sum.inr (Sum.inr k)) → D.ι (phi k) = Ideal.Quotient.mk _ (D.C.coord l)
  hΦ : ∀ (a : zc.A) (x : D.R) (s₀ : zc.S), (x : Kh) = ι (a : K) → zc.fch.ι a = Ideal.Quotient.mk _ s₀ →
        D.ι x = Ideal.Quotient.mk _ (Φ s₀)

def NonemptyProductDoubleChartOverData : Prop := ∀ {Λ K Kh kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field Kh] [Algebra Λ Kh]
  [Field kb] [Field Kb] [Algebra kb Kb] {jj r : ℕ} (F : EquivariantBoundaryVariety Λ K jj) (FGh : TorusGrading Λ Kh (jj + r))
  (ι : K →ₐ[Λ] Kh) (X : Fin r → Kh) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ Kh kb Kb)
  (zc : ZariskiChart p (pullback F.X F.π) F.X),
  IsProductDoubleChartOver F FGh ι X D zc → Nonempty (ProductDoubleChartOverData F FGh ι X D zc)

abbrev ProductDoubleChartOverData.numUnmatched {Λ K Kh kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field Kh] [Algebra Λ Kh] [Field kb]
    [Field Kb] [Algebra kb Kb] {jj r : ℕ} {F : EquivariantBoundaryVariety Λ K jj} {FGh : TorusGrading Λ Kh (jj + r)}
    {ι : K →ₐ[Λ] Kh} {X : Fin r → Kh} {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ Kh kb Kb}
    {zc : ZariskiChart p (pullback F.X F.π) F.X} (P : ProductDoubleChartOverData F FGh ι X D zc) : ℕ :=
  Fintype.card {i : Fin r // i ∉ P.I}

noncomputable def ProductDoubleChartOverData.componentLabel {Λ K Kh kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field Kh] [Algebra Λ Kh]
    [Field kb] [Field Kb] [Algebra kb Kb] {jj r : ℕ} {F : EquivariantBoundaryVariety Λ K jj} {FGh : TorusGrading Λ Kh (jj + r)}
    {ι : K →ₐ[Λ] Kh} {X : Fin r → Kh} {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ Kh kb Kb}
    {zc : ZariskiChart p (pullback F.X F.π) F.X} (P : ProductDoubleChartOverData F FGh ι X D zc) : Fin r ≃ ↥P.J ⊕ Fin P.numUnmatched :=
  (Equiv.sumCompl (· ∈ P.I)).symm.trans (Equiv.sumCongr P.μ (Fintype.equivFin _))

def CorrespondModUniformizer {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb]
    {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {K : Type u} [Field K] [Algebra Λ K] {jj : ℕ} {F : EquivariantBoundaryVariety Λ K jj}
    (TD : TiltProductData Vp Λ kb red K t jj F) (g : TD.AA) (hb : TD.AAb) (x : TD.Kh) (xb : TD.Kb) : Prop :=
  ∃ (m : ℕ) (a : TD.AA) (b : TD.AAb), x * (g : TD.Kh) ^ m = a ∧ xb * (hb : TD.Kb) ^ m = b ∧
    TD.residueEquiv (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ b

def ExistsChartResidueMap (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] :
    Prop :=
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} (FV : EquivariantBoundaryVariety Λ KV j)
    (TD : TiltProductData Vp Λ kb red KV t j FV) (ek : IsSurjectiveReductionWithKernel p red t), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters FV t →
    ∀ (zc : ZariskiChart p (pullback FV.X FV.π) FV.X) (kap : KerLeKerReduction red zc) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ TD.Kh kb TD.Kb)
      (P : ProductDoubleChartOverData FV TD.T.F.G TD.ι TD.coord D zc) (g : TD.AA) (hb : TD.AAb),
    D ∈ TD.T.ch → IsHomogeneousZariskiChart FV zc → (g : TD.Kh) ≠ 0 → D.R = adjoinInverse TD.AA (g : TD.Kh) → (hb : TD.Kb) ≠ 0 →
    D.Rb = adjoinInverse TD.AAb (hb : TD.Kb) → TD.residueEquiv (Ideal.Quotient.mk _ g) = Ideal.Quotient.mk _ hb →
    ∃ (q : TorsorAlgebra p zc.C P.J P.numUnmatched →+* D.Rb ⧸ Ideal.span {D.πRb}) (φb : Fin P.e → D.Rb),
      (∀ c : kb, q (residueFieldToTorsorAlgebraOfChart p ek kap P.J P.numUnmatched c) = algebraMap kb _ c) ∧
      (∀ (a : zc.A) (xb : D.Rb), CorrespondModUniformizer TD g hb (TD.ι (a : KV)) xb → q (ofChartAlgebra p zc P.J P.numUnmatched a) = Ideal.Quotient.mk _ xb) ∧
      (∀ i (hi : i ∈ P.I) (xb : D.Rb), CorrespondModUniformizer TD g hb (P.lam i : TD.Kh) xb →
        q (torsorVar p zc.C P.J P.numUnmatched (Sum.inl (P.μ ⟨i, hi⟩))) = Ideal.Quotient.mk _ xb) ∧
      (∀ i (hi : i ∉ P.I) (xb : D.Rb), (xb : TD.Kb) = TD.tiltCoord i →
        q (torsorVar p zc.C P.J P.numUnmatched (Sum.inr (Fintype.equivFin _ ⟨i, hi⟩))) = Ideal.Quotient.mk _ xb) ∧
      (∀ k, CorrespondModUniformizer TD g hb (P.phi k : TD.Kh) (φb k)) ∧
      ∀ f : D.Rb, ∃ u w : D.Rb, IsUnit (Ideal.Quotient.mk (Ideal.span {D.πRb}) w) ∧
        Ideal.Quotient.mk (Ideal.span {D.πRb}) (f * w) = Ideal.Quotient.mk _ u ∧
        Ideal.Quotient.mk (Ideal.span {D.πRb}) u ∈ Algebra.adjoin kb (Set.range q ∪ Set.range (fun k => Ideal.Quotient.mk _ (φb k))) ∧
        Ideal.Quotient.mk (Ideal.span {D.πRb}) w ∈ Algebra.adjoin kb (Set.range q ∪ Set.range (fun k => Ideal.Quotient.mk _ (φb k)))

def ExistsChartResidueMapOfResidueChar (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] :
    Prop :=
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} (FV : EquivariantBoundaryVariety Λ KV j)
    (TD : TiltProductData Vp Λ kb red KV t j FV) (ek : IsSurjectiveReductionWithKernel p red t), FV.p = p → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters FV t →
    ∀ (zc : ZariskiChart p (pullback FV.X FV.π) FV.X) (kap : KerLeKerReduction red zc) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ TD.Kh kb TD.Kb)
      (P : ProductDoubleChartOverData FV TD.T.F.G TD.ι TD.coord D zc) (g : TD.AA) (hb : TD.AAb),
    D ∈ TD.T.ch → IsHomogeneousZariskiChart FV zc → (g : TD.Kh) ≠ 0 → D.R = adjoinInverse TD.AA (g : TD.Kh) → (hb : TD.Kb) ≠ 0 →
    D.Rb = adjoinInverse TD.AAb (hb : TD.Kb) → TD.residueEquiv (Ideal.Quotient.mk _ g) = Ideal.Quotient.mk _ hb →
    ∃ (q : TorsorAlgebra p zc.C P.J P.numUnmatched →+* D.Rb ⧸ Ideal.span {D.πRb}) (φb : Fin P.e → D.Rb),
      (∀ c : kb, q (residueFieldToTorsorAlgebraOfChart p ek kap P.J P.numUnmatched c) = algebraMap kb _ c) ∧
      (∀ (a : zc.A) (xb : D.Rb), CorrespondModUniformizer TD g hb (TD.ι (a : KV)) xb → q (ofChartAlgebra p zc P.J P.numUnmatched a) = Ideal.Quotient.mk _ xb) ∧
      (∀ i (hi : i ∈ P.I) (xb : D.Rb), CorrespondModUniformizer TD g hb (P.lam i : TD.Kh) xb →
        q (torsorVar p zc.C P.J P.numUnmatched (Sum.inl (P.μ ⟨i, hi⟩))) = Ideal.Quotient.mk _ xb) ∧
      (∀ i (hi : i ∉ P.I) (xb : D.Rb), (xb : TD.Kb) = TD.tiltCoord i →
        q (torsorVar p zc.C P.J P.numUnmatched (Sum.inr (Fintype.equivFin _ ⟨i, hi⟩))) = Ideal.Quotient.mk _ xb) ∧
      (∀ k, CorrespondModUniformizer TD g hb (P.phi k : TD.Kh) (φb k)) ∧
      ∀ f : D.Rb, ∃ u w : D.Rb, IsUnit (Ideal.Quotient.mk (Ideal.span {D.πRb}) w) ∧
        Ideal.Quotient.mk (Ideal.span {D.πRb}) (f * w) = Ideal.Quotient.mk _ u ∧
        Ideal.Quotient.mk (Ideal.span {D.πRb}) u ∈ Algebra.adjoin kb (Set.range q ∪ Set.range (fun k => Ideal.Quotient.mk _ (φb k))) ∧
        Ideal.Quotient.mk (Ideal.span {D.πRb}) w ∈ Algebra.adjoin kb (Set.range q ∪ Set.range (fun k => Ideal.Quotient.mk _ (φb k)))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
