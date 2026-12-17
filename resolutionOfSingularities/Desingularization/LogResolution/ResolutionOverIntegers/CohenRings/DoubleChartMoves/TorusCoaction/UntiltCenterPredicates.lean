import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.IntegralChartsAndProductExtensions
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence
  Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb]
  {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {FV : EquivariantBoundaryVariety Λ KV j}
  {TD : TiltProductData Vp Λ kb red KV t j FV} {ek : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.IsSurjectiveReductionWithKernel p red t}

abbrev FreeFiberCoordIndex (CD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltChart TD ek) : Type := {i // i ∈ CD.P.I} ⊕ {i // i ∉ CD.P.I} ⊕ Fin CD.P.e

def freeFiberCoordValue (CD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltChart TD ek) : FreeFiberCoordIndex CD → TD.Kh :=
  Sum.elim (fun i => ((CD.P.lam i.1 : CD.D.R) : TD.Kh)) (Sum.elim (fun i => TD.coord i.1) (fun k => ((CD.P.phi k : CD.D.R) : TD.Kh)))

def unitCoords (CD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltChart TD ek) : Set (FreeFiberCoordIndex CD) := {s | ∀ k, s ≠ Sum.inr (Sum.inr k)}
end

def HasBoundaryCenterAndSupportMem (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [CharP kb p] : Prop :=
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {KV : Type u} [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ}
    (F FV : EquivariantBoundaryVariety Λ KV j) (V : PointSpace Λ KV) (ek : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.IsSurjectiveReductionWithKernel p red t), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltStandingHypotheses Vp red F FV V ek →
    ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F V,
    ∃ z ∈ V, IsCenter P z ∧ (1 : KV) ∉ pullback FV.X FV.π z ∧ P.R ∈ V

def BoundaryPointDominatedByChart (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [CharP kb p] : Prop :=
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {KV : Type u} [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ}
    (F FV : EquivariantBoundaryVariety Λ KV j) (V : PointSpace Λ KV) (TD : TiltProductData Vp Λ kb red KV t j FV) (ek : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.IsSurjectiveReductionWithKernel p red t) (m : ℕ)
    (CD : Fin m → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltChart TD ek), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltStandingHypotheses Vp red F FV V ek →
    (∀ Rb ∈ TD.T.Fb.X, (1 : TD.Kb) ∉ pullback TD.T.Fb.X TD.T.Fb.π Rb → ∃ a, Rb ∈ spec (CD a).D.Rb) →
    ∀ z ∈ V, (1 : KV) ∉ pullback FV.X FV.π z →
    ∃ (a : Fin m) (R : Subalgebra Λ TD.Kh), R ∈ spec (CD a).D.R ∧ (∀ x ∈ z, TD.ι x ∈ R) ∧ ∀ x ∈ nonUnitsIn z, TD.ι x ∈ nonUnitsIn R

def MemZariskiChartSpecOfDominated (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [CharP kb p] : Prop :=
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {KV : Type u} [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ}
    (F FV : EquivariantBoundaryVariety Λ KV j) (V : PointSpace Λ KV) (TD : TiltProductData Vp Λ kb red KV t j FV) (ek : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.IsSurjectiveReductionWithKernel p red t)
    (CD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltChart TD ek), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltStandingHypotheses Vp red F FV V ek →
    ∀ z ∈ V, ∀ R ∈ spec CD.D.R, (∀ x ∈ z, TD.ι x ∈ R) → (∀ x ∈ nonUnitsIn z, TD.ι x ∈ nonUnitsIn R) →
    z ∈ spec CD.zc.A ∧ ∀ S ∈ V, z ≤ S → S ∈ spec CD.zc.A

def ExistsLocalizingPolyPresentation (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [CharP kb p] : Prop :=
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {KV : Type u} [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ}
    (F FV : EquivariantBoundaryVariety Λ KV j) (V : PointSpace Λ KV) (TD : TiltProductData Vp Λ kb red KV t j FV) (ek : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.IsSurjectiveReductionWithKernel p red t)
    (CD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltChart TD ek), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltStandingHypotheses Vp red F FV V ek →
    ∀ z ∈ spec CD.zc.A, ∀ R ∈ spec CD.D.R, (∀ x ∈ z, TD.ι x ∈ R) → (∀ x ∈ nonUnitsIn z, TD.ι x ∈ nonUnitsIn R) →
    ∃ (H : MvPolynomial (FreeFiberCoordIndex CD) KV) (d₀ : FreeFiberCoordIndex CD →₀ ℕ), (∀ d, H.coeff d ∈ CD.zc.A) ∧ (∃ d, IsUnitIn z (H.coeff d)) ∧
      (∀ s ∈ d₀.support, s ∈ unitCoords CD) ∧
      CD.P.h₀ * (∏ s ∈ d₀.support, freeFiberCoordValue CD s ^ d₀ s) = MvPolynomial.eval₂ TD.ι.toRingHom (freeFiberCoordValue CD) H

def ExistsUntiltExtensionOverFreeVariables (Vp : PerfectCompleteValuation p O) : Prop :=
  ∀ (Λ K K₂ : Type u) [CommRing Λ] [Field K] [Algebra Λ K] [Field K₂] [Algebra Λ K₂] {mt : ℕ} (t : Fin mt → Λ)
    (ι : K →ₐ[Λ] K₂) (σ : Type) [Fintype σ] (y : σ → K₂) (Q : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ K t) (c : σ → O),
    (∀ P : MvPolynomial σ K, MvPolynomial.eval₂ ι.toRingHom y P = 0 → P = 0) →
    ∃ Q' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ K₂ t, UntiltPointRestriction.IsRestriction ι Q' Q ∧ (∀ i, IsTiltAt Q' (y i) (c i)) ∧
      ∀ f ∈ Q'.R, ∃ a b : MvPolynomial σ K, (∀ d, a.coeff d ∈ Q.R) ∧ (∀ d, b.coeff d ∈ Q.R) ∧
        IsUnitIn Q'.R (MvPolynomial.eval₂ ι.toRingHom y b) ∧
        f * MvPolynomial.eval₂ ι.toRingHom y b = MvPolynomial.eval₂ ι.toRingHom y a

def ExistsUnitValueOfUnitCoeff (Vp : PerfectCompleteValuation p O) : Prop :=
  ∀ (σ : Type) [Fintype σ] (G : MvPolynomial σ O) (U : Set σ), (∃ d, Vp.v (G.coeff d) = 1) →
    ∃ c : σ → O, (∀ i ∈ U, Vp.v (c i) = 1) ∧ Vp.v (MvPolynomial.eval c G) = 1

def ExistsTeichmullerValuesWithUnitValue (Vp : PerfectCompleteValuation p O) : Prop :=
  ∀ (Λ K : Type u) [CommRing Λ] [Field K] [Algebra Λ K] {mt : ℕ} (t : Fin mt → Λ) (Q : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ K t)
    (z : Subalgebra Λ K) (σ : Type) [Fintype σ] (H : MvPolynomial σ K) (U : Set σ),
    IsCenter Q z → (∀ d, H.coeff d ∈ z) → (∃ d, IsUnitIn z (H.coeff d)) →
    ∃ c : σ → O, (∀ i ∈ U, Vp.v (c i) = 1) ∧
      ∀ (K₂ : Type u) [Field K₂] [Algebra Λ K₂] (ι : K →ₐ[Λ] K₂) (y : σ → K₂) (Q' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ K₂ t),
        UntiltPointRestriction.IsRestriction ι Q' Q → (∀ i, IsTiltAt Q' (y i) (c i)) → Q'.seminorm (MvPolynomial.eval₂ ι.toRingHom y H) = 1

def ExtensionSupportMemChartSpec (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [CharP kb p] : Prop :=
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {KV : Type u} [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ}
    (F FV : EquivariantBoundaryVariety Λ KV j) (V : PointSpace Λ KV) (TD : TiltProductData Vp Λ kb red KV t j FV) (ek : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.IsSurjectiveReductionWithKernel p red t)
    (CD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltChart TD ek), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltStandingHypotheses Vp red F FV V ek →
    ∀ (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ KV t) (z : Subalgebra Λ KV), z ∈ spec CD.zc.A → IsCenter P z → P.R ∈ spec CD.zc.A →
    ∀ (H : MvPolynomial (FreeFiberCoordIndex CD) KV) (d₀ : FreeFiberCoordIndex CD →₀ ℕ), (∀ d, H.coeff d ∈ CD.zc.A) → (∀ s ∈ d₀.support, s ∈ unitCoords CD) →
      CD.P.h₀ * (∏ s ∈ d₀.support, freeFiberCoordValue CD s ^ d₀ s) = MvPolynomial.eval₂ TD.ι.toRingHom (freeFiberCoordValue CD) H →
    ∀ (c : FreeFiberCoordIndex CD → O), (∀ s ∈ unitCoords CD, Vp.v (c s) = 1) →
    ∀ Q' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ TD.Kh t, UntiltPointRestriction.IsRestriction TD.ι Q' P → (∀ s, IsTiltAt Q' (freeFiberCoordValue CD s) (c s)) →
      (∀ f ∈ Q'.R, ∃ a b : MvPolynomial (FreeFiberCoordIndex CD) KV, (∀ d, a.coeff d ∈ P.R) ∧ (∀ d, b.coeff d ∈ P.R) ∧
        IsUnitIn Q'.R (MvPolynomial.eval₂ TD.ι.toRingHom (freeFiberCoordValue CD) b) ∧
        f * MvPolynomial.eval₂ TD.ι.toRingHom (freeFiberCoordValue CD) b = MvPolynomial.eval₂ TD.ι.toRingHom (freeFiberCoordValue CD) a) →
      Q'.seminorm (MvPolynomial.eval₂ TD.ι.toRingHom (freeFiberCoordValue CD) H) = 1 →
      Q'.R ∈ spec CD.D.R ∧ Q'.seminorm CD.P.h₀ = 1

def ExtensionIsCentredInChart (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [CharP kb p] : Prop :=
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {KV : Type u} [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ}
    (F FV : EquivariantBoundaryVariety Λ KV j) (V : PointSpace Λ KV) (TD : TiltProductData Vp Λ kb red KV t j FV) (ek : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.IsSurjectiveReductionWithKernel p red t)
    (CD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltChart TD ek), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltStandingHypotheses Vp red F FV V ek →
    ∀ (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ KV t) (z : Subalgebra Λ KV), z ∈ spec CD.zc.A → IsCenter P z → ∀ (c : FreeFiberCoordIndex CD → O),
    (∀ s ∈ unitCoords CD, Vp.v (c s) = 1) →
    ∀ Q' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ TD.Kh t, UntiltPointRestriction.IsRestriction TD.ι Q' P → (∀ s, IsTiltAt Q' (freeFiberCoordValue CD s) (c s)) →
      Q'.R ∈ spec CD.D.R → Q'.seminorm CD.P.h₀ = 1 → ∃ R' ∈ spec CD.D.R, IsCenter Q' R'

def ExtensionUniformNormLtOne (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [CharP kb p] : Prop :=
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {KV : Type u} [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ}
    (F FV : EquivariantBoundaryVariety Λ KV j) (V : PointSpace Λ KV) (TD : TiltProductData Vp Λ kb red KV t j FV) (ek : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.IsSurjectiveReductionWithKernel p red t),
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TiltStandingHypotheses Vp red F FV V ek →
    ∀ (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ KV t), P ∈ boundaryPoints (Vp := Vp) (t := t) F V → P.R ∈ V →
    ∀ Q' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ TD.Kh t, UntiltPointRestriction.IsRestriction TD.ι Q' P → Q'.R ∈ TD.T.F.X →
      (1 : TD.Kh) ∈ TD.T.F.π Q'.R ∧ untiltIdealNorm TD.T.F.X TD.T.F.π Q' < 1

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.PointsOverCharts.UntiltPointCenter
