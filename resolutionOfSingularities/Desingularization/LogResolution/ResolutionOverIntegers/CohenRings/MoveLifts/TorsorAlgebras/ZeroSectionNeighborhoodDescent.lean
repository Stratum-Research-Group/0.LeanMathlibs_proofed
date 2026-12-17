import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.LinkedChartGeometry
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.HomogeneousInvolutionAndDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TranslatedCoordinateAtlas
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
  {TD : TiltProductData Vp Λ kb red KV t l FV} {ek : IsSurjectiveReductionWithKernel p red t} {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ}
  {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV} {V : PointSpace Λ KV}

def LinkedChart.IsChartTransport (L : LinkedChart TD ek F₀ N X' V) (ε : TorsorAlgebra p L.tauData.c.C L.tauData.c.C.xs L.doubleChart.P.numUnmatched ≃+* L.CoordAlgebra) : Prop :=
  (∀ s, ε (ofChartRing p L.tauData.c.C L.tauData.c.C.xs L.doubleChart.P.numUnmatched s) = ofChartRing p L.doubleChart.zc.C L.doubleChart.P.J L.doubleChart.P.numUnmatched (L.eS s)) ∧
  (∀ i (hi : i ∈ L.tauData.c.C.xs) (hi' : Fin.cast L.hn i ∈ L.doubleChart.P.J),
    ε (torsorVar p L.tauData.c.C L.tauData.c.C.xs L.doubleChart.P.numUnmatched (Sum.inl ⟨i, hi⟩)) =
      torsorVar p L.doubleChart.zc.C L.doubleChart.P.J L.doubleChart.P.numUnmatched (Sum.inl ⟨Fin.cast L.hn i, hi'⟩)) ∧
  ∀ e, ε (torsorVar p L.tauData.c.C L.tauData.c.C.xs L.doubleChart.P.numUnmatched (Sum.inr e)) = torsorVar p L.doubleChart.zc.C L.doubleChart.P.J L.doubleChart.P.numUnmatched (Sum.inr e)

def LinkedChart.IsDescendedZeroSectionNbhdMap (L : LinkedChart TD ek F₀ N X' V) (τ : ZeroSectionNbhdMap L.CoordAlgebra L.tauData.cB.n) : Prop :=
  ∃ (pr : TorsorCoordRing p L.tauData.c.C L.doubleChart.P.numUnmatched →+* TorsorAlgebra p L.tauData.c.C L.tauData.c.C.xs L.doubleChart.P.numUnmatched)
    (ε : TorsorAlgebra p L.tauData.c.C L.tauData.c.C.xs L.doubleChart.P.numUnmatched ≃+* L.CoordAlgebra), IsStandardProjection p L.tauData.c.C L.doubleChart.P.numUnmatched pr ∧ L.IsChartTransport ε ∧
    τ.h = MvPolynomial.map (ε.toRingHom.comp pr) L.tauData.τL.h ∧
    ∃ prh : Localization.Away L.tauData.τL.h →+* Localization.Away τ.h,
      prh.comp (algebraMap _ _) = (algebraMap (MvPolynomial (Fin L.tauData.cB.n) L.CoordAlgebra) (Localization.Away τ.h)).comp
        (MvPolynomial.map (ε.toRingHom.comp pr)) ∧
      ∀ e, τ.tau (ε (pr e)) = prh (L.tauData.τL.tau e)

def LinkedChart.HasLiftTransfer (L : LinkedChart TD ek F₀ N X' V) {C : Type u} [CommRing C] (f : C) (x : Fin TD.r → C)
    (b : Fin L.tauData.cB.n → C) (s t' : L.CoordAlgebra →+* C ⧸ Ideal.span {f}) : Prop :=
  ∀ φ : C →+* O, φ f ≠ 0 → Vp.v (φ f) < 1 →
    ∀ (j : L.tauData.c.S →+* WittVector p O) (τ : Fin L.tauData.c.n → O), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp L.tauData.c.C j τ →
    Vp.v (φ f) = Vp.v (∏ i, τ i ^ L.tauData.c.C.α i) → L.IsReductionOf f x s φ j →
    ∀ jb : L.tauData.cB.S →+* WittVector p O, IsMoveLift Vp L.tauData.cB.C N (j.comp L.tauData.B.L.Φ) (fun c => φ (b c)) jb →
      IsDistinguished Vp (jb (L.tauData.cB.C.definingEquation p)) →
      ∃ (jQ : L.tauData.c.S →+* WittVector p O) (τQ : Fin L.tauData.c.n → O), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp L.tauData.c.C jQ τQ ∧
        IsSimilar Vp L.tauData.cB.C N jb (jQ.comp L.tauData.B.L.Φ) (fun v => j (L.tauData.B.v v)) (fun v => jQ (L.tauData.B.v v))
          (Vp.v (∏ i, τ i ^ L.tauData.c.C.α i)) ∧ L.IsReductionOf f x t' φ jQ
end

section
variable (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]

def ExistsDescendedZeroSectionNbhdMap : Prop :=
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV] [Algebra K₀ KV]
    [IsScalarTower Λ K₀ KV] {l : ℕ} (FV : EquivariantBoundaryVariety Λ KV l) (TD : TiltProductData Vp Λ kb red KV t l FV) (ek : IsSurjectiveReductionWithKernel p red t)
    (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t) (N : ℕ) (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV) (V : PointSpace Λ KV) (L : LinkedChart TD ek F₀ N X' V),
    ∃ τ : ZeroSectionNbhdMap L.CoordAlgebra L.tauData.cB.n, L.IsDescendedZeroSectionNbhdMap τ ∧ IsIdentityOnZeroSection τ ∧ IsAdditiveInFiberCoords τ ∧
      (∀ k, τ.tau (torsorCoord p L.doubleChart.zc.C L.doubleChart.P.J L.doubleChart.P.componentLabel k) = τ.baseMap (torsorCoord p L.doubleChart.zc.C L.doubleChart.P.J L.doubleChart.P.componentLabel k)) ∧
      ∀ c, τ.tau (residueFieldToTorsorAlgebraOfChart p ek L.doubleChart.kap L.doubleChart.P.J L.doubleChart.P.numUnmatched c) = τ.baseMap (residueFieldToTorsorAlgebraOfChart p ek L.doubleChart.kap L.doubleChart.P.J L.doubleChart.P.numUnmatched c)

def LiftTransferOfMonomialChart : Prop :=
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [Field KV] [Algebra Λ KV] [Algebra K₀ KV]
    [IsScalarTower Λ K₀ KV] {l : ℕ} (FV : EquivariantBoundaryVariety Λ KV l) (TD : TiltProductData Vp Λ kb red KV t l FV) (ek : IsSurjectiveReductionWithKernel p red t)
    (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t) (N : ℕ) (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV) (V : PointSpace Λ KV) (L : LinkedChart TD ek F₀ N X' V)
    (τ : ZeroSectionNbhdMap L.CoordAlgebra L.tauData.cB.n) (C : Type u) [CommRing C] (f : C) (x : Fin TD.r → C) (b : Fin L.tauData.cB.n → C)
    (s : L.CoordAlgebra →+* C ⧸ Ideal.span {f}) (sb : Localization.Away τ.h →+* C ⧸ Ideal.span {f}),
    MonicPolynomialsHaveRoots Vp → L.IsDescendedZeroSectionNbhdMap τ → f = ∏ k, x k ^ TD.α k → (∀ k, k ∉ L.doubleChart.P.I → IsUnit (x k)) →
    (∀ k (hk : k ∈ L.doubleChart.P.I), L.doubleChart.zc.C.α (L.doubleChart.P.μ ⟨k, hk⟩).1 = TD.α k) →
    sb.comp τ.baseMap = s → (∀ c, sb (τ.fiberCoord c) = Ideal.Quotient.mk _ (b c)) → L.HasLiftTransfer f x b s (sb.comp τ.tau)
end

def CompatibleCompRingHom (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Λ KV : Type u) [CommRing Λ] [Field KV] [Algebra Λ KV] (π : IdealSheaf Λ KV) (U : PointSpace Λ KV)
    (c₁ c₂ : ZariskiChart p π U) (J₁ : Finset (Fin c₁.n)) (J₂ : Finset (Fin c₂.n)) (r r₁ r₂ : ℕ)
    (lab₁ : Fin r ≃ ↥J₁ ⊕ Fin r₁) (lab₂ : Fin r ≃ ↥J₂ ⊕ Fin r₂) (W W' : Type u) [CommRing W] [CommRing W']
    (g : W →+* W') (u₁ : TorsorAlgebra p c₁.C J₁ r₁ →+* W) (u₂ : TorsorAlgebra p c₂.C J₂ r₂ →+* W),
    DefineSamePoint c₁ c₂ J₁ J₂ lab₁ lab₂ u₁ u₂ → DefineSamePoint c₁ c₂ J₁ J₂ lab₁ lab₂ (g.comp u₁) (g.comp u₂)

def PowerSeriesMapExtendsToLocalization : Prop :=
  ∀ (E W : Type u) [CommRing E] [CommRing W] (n : ℕ) (u : E →+* W) (Ψ : E →+* MvPowerSeries (Fin n) E)
    (ut : Localization ((IsUnit.submonoid W).comap u) →+* W), ut.comp (algebraMap _ _) = u →
    (∀ e, MvPowerSeries.constantCoeff (Ψ e) = e) →
    ∃ Ψ' : Localization ((IsUnit.submonoid W).comap u) →+*
        MvPowerSeries (Fin n) (Localization ((IsUnit.submonoid W).comap u)),
      (∀ e, Ψ' (algebraMap _ _ e) = MvPowerSeries.map (algebraMap _ _) (Ψ e)) ∧
      ∀ D : W →+* MvPowerSeries (Fin n) W, (∀ e, D (u e) = MvPowerSeries.map u (Ψ e)) →
        ∀ e', D (ut e') = MvPowerSeries.map ut (Ψ' e')

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions
