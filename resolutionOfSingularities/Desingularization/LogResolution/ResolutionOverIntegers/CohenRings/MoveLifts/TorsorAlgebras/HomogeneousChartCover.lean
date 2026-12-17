import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltChart
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def HasHomogeneousChartPairs {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb]
    {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {K : Type u} [Field K] [Algebra Λ K] {jj : ℕ} {F : EquivariantBoundaryVariety Λ K jj}
    (TD : TiltProductData Vp Λ kb red K t jj F) : Prop :=
  ∀ R ∈ TD.T.F.X, (1 : TD.Kh) ∉ pullback TD.T.F.X TD.T.F.π R → ∀ R₀ ∈ F.X, (∀ x ∈ R₀, TD.ι x ∈ R) →
    (∀ x ∈ nonUnitsIn R₀, TD.ι x ∈ nonUnitsIn R) →
    ∀ zc : ZariskiChart p (pullback F.X F.π) F.X, IsHomogeneousZariskiChart F zc → R₀ ∈ spec zc.A →
    ∀ O' : PointSpace Λ TD.Kh, IsOpenSubspace O' TD.T.F.X → TD.T.F.G.IsCoveredByHomogeneousCharts O' → R ∈ O' →
    ∃ D ∈ TD.T.ch, R ∈ spec D.R ∧ spec D.R ⊆ O' ∧ IsProductDoubleChartOver F TD.T.F.G TD.ι TD.coord D zc ∧
      (∃ (g : TD.AA) (hb : TD.AAb) (l : Fin (jj + TD.r) → ℤ), ((g : TD.AA) : TD.Kh) ∈ TD.T.F.G.pc l ∧
          ((hb : TD.AAb) : TD.Kb) ∈ TD.T.Fb.G.pc l ∧ ((g : TD.AA) : TD.Kh) ≠ 0 ∧ ((hb : TD.AAb) : TD.Kb) ≠ 0 ∧
          D.R = adjoinInverse TD.AA ((g : TD.AA) : TD.Kh) ∧ D.Rb = adjoinInverse TD.AAb ((hb : TD.AAb) : TD.Kb) ∧
          TD.residueEquiv (Ideal.Quotient.mk _ g) = Ideal.Quotient.mk _ hb) ∧ IsGradedDoubleChart TD.T.F.G TD.T.Fb.G D ∧ TD.IsGradedDoubleChart D

def ExistsFiniteHomogeneousGradedDoubleChartCover (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] : Prop :=
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} (FV : EquivariantBoundaryVariety Λ KV j)
    (TD : TiltProductData Vp Λ kb red KV t j FV), HasHomogeneousChartPairs TD →
    ∀ (good : ZariskiChart p (pullback FV.X FV.π) FV.X → Subalgebra Λ KV → Prop),
    (∀ R₀ ∈ FV.X, (1 : KV) ∉ pullback FV.X FV.π R₀ →
      ∃ zc : ZariskiChart p (pullback FV.X FV.π) FV.X, IsHomogeneousZariskiChart FV zc ∧ R₀ ∈ spec zc.A ∧ good zc R₀) →
    ∃ (m : ℕ) (zc : Fin m → ZariskiChart p (pullback FV.X FV.π) FV.X) (R0 : Fin m → Subalgebra Λ KV)
      (D : Fin m → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ TD.Kh kb TD.Kb) (g : Fin m → TD.AA) (hb : Fin m → TD.AAb),
      (∀ a, good (zc a) (R0 a) ∧ IsHomogeneousZariskiChart FV (zc a) ∧ R0 a ∈ spec (zc a).A ∧ (1 : KV) ∉ pullback FV.X FV.π (R0 a) ∧
        D a ∈ TD.T.ch ∧ IsProductDoubleChartOver FV TD.T.F.G TD.ι TD.coord (D a) (zc a) ∧ IsGradedDoubleChart TD.T.F.G TD.T.Fb.G (D a) ∧ TD.IsGradedDoubleChart (D a) ∧
        (g a : TD.Kh) ≠ 0 ∧ (D a).R = adjoinInverse TD.AA (g a : TD.Kh) ∧ TD.T.F.G.IsHomogeneous (D a).R ∧
        (hb a : TD.Kb) ≠ 0 ∧ (D a).Rb = adjoinInverse TD.AAb (hb a : TD.Kb) ∧ TD.T.Fb.G.IsHomogeneous (D a).Rb ∧
        TD.residueEquiv (Ideal.Quotient.mk _ (g a)) = Ideal.Quotient.mk _ (hb a) ∧
        (∃ l, (g a : TD.Kh) ∈ TD.T.F.G.pc l ∧ (hb a : TD.Kb) ∈ TD.T.Fb.G.pc l) ∧
        ∃ R ∈ spec (D a).R, (∀ x ∈ R0 a, TD.ι x ∈ R) ∧ ∀ x ∈ nonUnitsIn (R0 a), TD.ι x ∈ nonUnitsIn R) ∧
      (∀ Rb ∈ TD.T.Fb.X, (1 : TD.Kb) ∉ pullback TD.T.Fb.X TD.T.Fb.π Rb → ∃ a, Rb ∈ spec (D a).Rb) ∧
      ∃ xa : TD.AAb, (xa : TD.Kb) = ∏ i, TD.tiltCoord i ^ TD.α i ∧
        (1 : TD.AAb) ∈ Ideal.span (insert xa (Set.range hb))

def ExistsFiniteHomogeneousTiltChartCover (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] :
    Prop :=
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} (FV : EquivariantBoundaryVariety Λ KV j)
    (TD : TiltProductData Vp Λ kb red KV t j FV) (ek : IsSurjectiveReductionWithKernel p red t), HasHomogeneousChartPairs TD → FV.p = p →
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters FV t →
    (good : ZariskiChart p (pullback FV.X FV.π) FV.X → Subalgebra Λ KV → Prop) →
    (∀ R₀ ∈ FV.X, (1 : KV) ∉ pullback FV.X FV.π R₀ →
      ∃ zc : ZariskiChart p (pullback FV.X FV.π) FV.X, IsHomogeneousZariskiChart FV zc ∧ R₀ ∈ spec zc.A ∧ good zc R₀) →
    ∃ (m : ℕ) (CD : Fin m → TiltChart TD ek), (∀ a, good (CD a).zc (CD a).R0) ∧
      (∀ a, ∃ l, ((CD a).g : TD.Kh) ∈ TD.T.F.G.pc l ∧ ((CD a).hb : TD.Kb) ∈ TD.T.Fb.G.pc l) ∧
      (∀ Rb ∈ TD.T.Fb.X, (1 : TD.Kb) ∉ pullback TD.T.Fb.X TD.T.Fb.π Rb → ∃ a, Rb ∈ spec (CD a).D.Rb) ∧
      ∃ xa : TD.AAb, (xa : TD.Kb) = ∏ i, TD.tiltCoord i ^ TD.α i ∧
        (1 : TD.AAb) ∈ Ideal.span (insert xa (Set.range (fun a => (CD a).hb)))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
