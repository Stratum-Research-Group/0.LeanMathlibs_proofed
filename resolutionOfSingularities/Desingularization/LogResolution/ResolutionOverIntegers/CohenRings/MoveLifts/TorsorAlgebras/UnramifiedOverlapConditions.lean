import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TranslatedCoordinateAtlas
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations (LocalPresentation HasCoeffsIn)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def familyThetaCoord {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ}
    {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {FV : EquivariantBoundaryVariety Λ KV j}
    {TD : TiltProductData Vp Λ kb red KV t j FV} {ek : IsSurjectiveReductionWithKernel p red t} {m : ℕ} (CD : Fin m → TiltChart TD ek) {n0 : ℕ}
    (hn : ∀ a, (CD a).zc.n = n0) (a : Fin m) (i : Fin n0) : TD.Kb :=
  (CD a).radiusCoord (Fin.cast (hn a).symm i)

def ExistsUnramifiedOverlapChart (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] : Prop :=
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} (FV : EquivariantBoundaryVariety Λ KV j)
    (TD : TiltProductData Vp Λ kb red KV t j FV) (ek : IsSurjectiveReductionWithKernel p red t) {m : ℕ} (CD : Fin m → TiltChart TD ek) (n0 : ℕ)
    (hn : ∀ a, (CD a).zc.n = n0) (T : TD.Kb), FV.p = p → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters FV t →
    (∃ γ : Fin TD.r → ℕ, (∀ i, γ i ≤ TD.α i) ∧ T = ∏ i, TD.tiltCoord i ^ γ i) →
    ∀ a b, a ≠ b → ∀ R ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (CD a).D.Rb ∩ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (CD b).D.Rb, ∀ hT : T ∈ R,
      ∃ (E' : Type u) (_ : CommRing E') (_ : Algebra (IntegralCoordinateRing kb TD.r n0) E') (_ : Algebra.FormallyUnramified (IntegralCoordinateRing kb TD.r n0) E')
        (σ : E' →+* R ⧸ Ideal.span {(⟨T, hT⟩ : R)}),
        (∀ q, ∃ x : R, (x : TD.Kb) = Sum.elim TD.tiltCoord (familyThetaCoord CD hn b) q ∧
          σ (algebraMap (IntegralCoordinateRing kb TD.r n0) E' (MvPolynomial.X q)) = Ideal.Quotient.mk _ x) ∧
        ∀ i, ∃ x : R, (x : TD.Kb) = familyThetaCoord CD hn a i ∧ Ideal.Quotient.mk (Ideal.span {(⟨T, hT⟩ : R)}) x ∈ Set.range σ

def ExistsUnramifiedOverlapTaylorMap (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] : Prop :=
  ∀ (red : Λ →+* kb) {mt : ℕ} (t : Fin mt → Λ) {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} (FV : EquivariantBoundaryVariety Λ KV j)
    (TD : TiltProductData Vp Λ kb red KV t j FV) (ek : IsSurjectiveReductionWithKernel p red t) {m : ℕ} (CD : Fin m → TiltChart TD ek) (n0 e0 : ℕ)
    (hn : ∀ a, (CD a).zc.n = n0) (he : ∀ a, (CD a).P.e = e0) (T : TD.Kb), FV.p = p → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters FV t →
    (∃ γ : Fin TD.r → ℕ, (∀ i, γ i ≤ TD.α i) ∧ T = ∏ i, TD.tiltCoord i ^ γ i) →
    ∀ a b, a ≠ b → ∀ R ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (CD a).D.Rb ∩ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (CD b).D.Rb, ∀ hT : T ∈ R, ∀ q : LocalPresentation kb TD.Kb,
      IsMixedTaylorPresentation (⟨n0, e0, TD.tiltCoord, familyThetaCoord CD hn a, fun k => (CD a).unitCoord (Fin.cast (he a).symm k)⟩ : MixedCoordinates TD.Kb TD.r) T q →
      ∃ (E' : Type u) (_ : CommRing E') (_ : Algebra (IntegralCoordinateRing kb TD.r n0) E') (_ : Algebra.FormallyUnramified (IntegralCoordinateRing kb TD.r n0) E')
        (tl : E' →+* R ⧸ Ideal.span {(⟨T, hT⟩ : R)}) (Ψ : E' →+* MvPowerSeries (Fin q.N) E'),
        (∀ q', ∃ x : R, (x : TD.Kb) = Sum.elim TD.tiltCoord (familyThetaCoord CD hn b) q' ∧
          tl (algebraMap (IntegralCoordinateRing kb TD.r n0) E' (MvPolynomial.X q')) = Ideal.Quotient.mk _ x) ∧
        (∀ i, ∃ x : R, (x : TD.Kb) = familyThetaCoord CD hn b i ∧ Ideal.Quotient.mk (Ideal.span {(⟨T, hT⟩ : R)}) x ∈ Set.range tl) ∧
        ∀ (x : R) (e : E') (hx : HasCoeffsIn (R : Set TD.Kb) (q.τ x)), Ideal.Quotient.mk _ x = tl e →
          reductionModT R ⟨T, hT⟩ (q.τ x) hx = MvPowerSeries.map tl (Ψ e)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
