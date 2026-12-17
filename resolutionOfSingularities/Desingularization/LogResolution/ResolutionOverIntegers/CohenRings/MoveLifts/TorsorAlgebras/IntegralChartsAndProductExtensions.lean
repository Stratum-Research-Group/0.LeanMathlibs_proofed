import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.CorrespondenceData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltChart
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.PointCorrespondence Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ZeroSectionNeighborhood
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb]
  {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {FV : EquivariantBoundaryVariety Λ KV j}
  {TD : TiltProductData Vp Λ kb red KV t j FV} {ek : IsSurjectiveReductionWithKernel p red t}

structure ProductExtension (CD : TiltChart TD ek) (K : Type u) [Field K] [Algebra kb K] where
  ib : TD.Kb →ₐ[kb] K
  N1 : ℕ
  β : Fin N1 → K
  indep : AlgebraicIndependent ib.fieldRange β
  h : K
  h_ne : h ≠ 0
  h_pol : ∃ P : MvPolynomial (Fin N1) TD.Kb, (∀ d, P.coeff d ∈ CD.D.Rb) ∧
    MvPolynomial.aeval β (MvPolynomial.map ib.toRingHom P) = h ∧
    ∃ c ∈ CD.D.Rb, MvPolynomial.constantCoeff P = 1 + (CD.D.πRb : TD.Kb) * c
  A : Subalgebra kb K
  A_eq : A = productChart ib β CD.D.Rb h
  πA : A
  hπA : (πA : K) = ib (CD.D.πRb : TD.Kb)
  sπ : TorsorAlgebra p CD.zc.C CD.P.J CD.P.numUnmatched →+* A ⧸ Ideal.span {πA}
  hsπ : ∀ e (x : CD.D.Rb) (hx : ib (x : TD.Kb) ∈ A), CD.q e = Ideal.Quotient.mk _ x → sπ e = Ideal.Quotient.mk _ ⟨_, hx⟩

def ProductExtension.IsIntegralCentredPoint {CD : TiltChart TD ek} {K : Type u} [Field K] [Algebra kb K] (E : ProductExtension CD K) (ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K) : Prop :=
  ζ.R ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec E.A ∧ (∀ a : E.A, ∃ c : O, HasValue Vp ζ a c) ∧
    ∃ c : O, HasValue Vp ζ (E.πA : K) c ∧ c ≠ 0 ∧ Vp.v c < 1

def ProductExtension.HasCompatibleReduction {CD : TiltChart TD ek} {K : Type u} [Field K] [Algebra kb K] (E : ProductExtension CD K) (_hp : FV.p = p)
    (ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K) (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ KV t) : Prop :=
  ∃ (j' : CD.zc.S →+* WittVector p O) (τ₀ ξ : Fin CD.zc.n → O) (ξe : Fin CD.P.numUnmatched → O)
    (ρ : TorsorAlgebra p CD.zc.C CD.P.J CD.P.numUnmatched →+* O ⧸ Ideal.span {admissibleMonomial CD.zc.C ξ}),
    IsChartLift CD.zc (AlgHom.id Λ KV) P j' τ₀ ∧ (∀ l, l ∉ CD.P.J → ξ l = 1) ∧ (∀ e, Vp.v (ξe e) = 1) ∧
    IsAdmissible Vp CD.zc.C τ₀ ξ ∧
    (∀ a, HasValue Vp ζ (E.ib (TD.tiltCoord a)) (Sum.elim (fun l => ξ l.1) ξe (CD.P.componentLabel a))) ∧
    IsReductionOnTorsorAlgebra CD.zc.C CD.P.J j' ξ ξe (admissibleMonomial CD.zc.C ξ) ρ ∧
    ∀ e (a : E.A) (c : O), Ideal.Quotient.mk _ a = E.sπ e → HasValue Vp ζ a c → ρ e = Ideal.Quotient.mk _ c
end

def TiltStandingHypotheses (Vp : PerfectCompleteValuation p O) {Λ kb : Type u} [CommRing Λ] [Field kb] [CharP kb p]
    (red : Λ →+* kb) {mt : ℕ} {t : Fin mt → Λ} {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} (F FV : EquivariantBoundaryVariety Λ KV j)
    (V : PointSpace Λ KV) (_ek : IsSurjectiveReductionWithKernel p red t) : Prop :=
  ExistsWittBase p red t ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F t ∧ Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.ChartLifts.IsLargeResidueField Λ Vp ∧
  FV.X = V ∧ FV.G = F.G ∧ FV.π = pullback F.X F.π ∧ FV.p = F.p ∧ FV.p = p ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters FV t ∧
  MonicPolynomialsHaveRoots Vp ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks Vp kb

def LiesOverIffHasCompatibleReduction (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [CharP kb p] : Prop :=
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {KV : Type u} [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F FV : EquivariantBoundaryVariety Λ KV j) (V : PointSpace Λ KV)
    (TD : TiltProductData Vp Λ kb red KV t j FV) (ek : IsSurjectiveReductionWithKernel p red t) (CD : TiltChart TD ek) (K : Type u) [Field K] [Algebra kb K]
    (E : ProductExtension CD K) (hp : FV.p = p), TiltStandingHypotheses Vp red F FV V ek →
    ∀ (ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K) (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ KV t), E.IsIntegralCentredPoint ζ → P ∈ boundaryPoints F V →
      (LiesOver TD.T.toCompletionTiltPair TD.ι E.ib ζ P ↔ E.HasCompatibleReduction hp ζ P)

def TiltPointExtends (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] : Prop :=
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} (FV : EquivariantBoundaryVariety Λ KV j)
    (TD : TiltProductData Vp Λ kb red KV t j FV) (ek : IsSurjectiveReductionWithKernel p red t) (CD : TiltChart TD ek) (K : Type u) [Field K] [Algebra kb K]
    (E : ProductExtension CD K) (τP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb TD.Kb) (b₀ : Fin E.N1 → O), τP.R ∈ spec CD.D.Rb →
    (∀ x : CD.D.Rb, ∃ c : O, HasValue Vp τP x c) →
    (∃ c : O, HasValue Vp τP (CD.D.πRb : TD.Kb) c ∧ c ≠ 0 ∧ Vp.v c < 1) →
    (∀ (P : MvPolynomial (Fin E.N1) TD.Kb) (Pc : MvPolynomial (Fin E.N1) O), (∀ d, P.coeff d ∈ CD.D.Rb) →
      MvPolynomial.aeval E.β (MvPolynomial.map E.ib.toRingHom P) = E.h → (∀ d, HasValue Vp τP (P.coeff d) (Pc.coeff d)) →
      Vp.v (MvPolynomial.eval b₀ Pc) = 1) →
    ∃ ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K, E.IsIntegralCentredPoint ζ ∧ TiltPointRestriction.IsRestriction E.ib ζ τP ∧ ∀ b, HasValue Vp ζ (E.β b) (b₀ b)

def ExistsPointOverOnChart (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [CharP kb p] : Prop :=
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {KV : Type u} [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F FV : EquivariantBoundaryVariety Λ KV j) (V : PointSpace Λ KV)
    (TD : TiltProductData Vp Λ kb red KV t j FV) (ek : IsSurjectiveReductionWithKernel p red t) (CD : TiltChart TD ek) (K : Type u) [Field K] [Algebra kb K]
    (E : ProductExtension CD K), TiltStandingHypotheses Vp red F FV V ek →
    ∀ (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ KV t) (P' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ TD.Kh t), P ∈ boundaryPoints F V → UntiltPointRestriction.IsRestriction TD.ι P' P → P' ∈ boundaryPoints TD.T.F (spec CD.D.R) →
      ∃ ζ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint Vp kb K, E.IsIntegralCentredPoint ζ ∧ LiesOver TD.T.toCompletionTiltPair TD.ι E.ib ζ P ∧ ∀ b, HasValue Vp ζ (E.β b) 0

def ExistsCentredLiftInCharts (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] [CharP kb p] : Prop :=
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {KV : Type u} [Field KV] [Algebra Λ KV] [FaithfulSMul Λ KV] {j : ℕ} (F FV : EquivariantBoundaryVariety Λ KV j) (V : PointSpace Λ KV)
    (TD : TiltProductData Vp Λ kb red KV t j FV) (ek : IsSurjectiveReductionWithKernel p red t) (m : ℕ) (CD : Fin m → TiltChart TD ek), TiltStandingHypotheses Vp red F FV V ek →
    (∀ Rb ∈ TD.T.Fb.X, (1 : TD.Kb) ∉ pullback TD.T.Fb.X TD.T.Fb.π Rb → ∃ a, Rb ∈ spec (CD a).D.Rb) →
    ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F V, ∃ (a : Fin m) (P' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ TD.Kh t), UntiltPointRestriction.IsRestriction TD.ι P' P ∧ P' ∈ boundaryPoints TD.T.F (spec (CD a).D.R)

def ExistsIntegralChart (Vp : PerfectCompleteValuation p O) (kb : Type u) [Field kb] : Prop :=
  ∀ (A : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LocalizedFrame kb) (D : MixedChartData A.F) (ζ : TubeTiltPoint Vp A), ∃ i, ∀ a : D.A i, ∃ c : O, HasValue Vp ζ.1 a c

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
