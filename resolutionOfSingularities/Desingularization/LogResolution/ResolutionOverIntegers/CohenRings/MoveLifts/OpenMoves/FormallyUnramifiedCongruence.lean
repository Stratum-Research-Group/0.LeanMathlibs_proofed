import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.CongruenceAndNearness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltFrame
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TorsorAlgebra
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def EqOfFormallyUnramifiedOfCongModLtOne (Vp : PerfectCompleteValuation p O) : Prop := ∀ (kb : Type u) {n : ℕ} (S : Type u) [CommRing S]
  (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (J : Finset (Fin n)) {r r' : ℕ} (lab : Fin r ≃ ↥J ⊕ Fin r') (ϖ : O)
  (ρ ρ' : TorsorAlgebra p C J r' →+* O ⧸ Ideal.span {ϖ}),
  (polynomialToTorsorAlgebra p kb C J lab).FormallyUnramified → ϖ ≠ 0 →
  (∀ a, ρ (torsorCoord p C J lab a) = ρ' (torsorCoord p C J lab a)) → (∀ l, ρ (torsorRadiusCoord p C J r' l) = ρ' (torsorRadiusCoord p C J r' l)) →
  (∃ ϖ' : O, Vp.v ϖ' < 1 ∧ ∀ e, ρ e - ρ' e ∈ Ideal.span {Ideal.Quotient.mk (Ideal.span {ϖ}) ϖ'}) → ρ = ρ'

def ExistsOpenMove (Vp : PerfectCompleteValuation p O) : Prop := ∀ (kb : Type u) [Field kb] (A : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LocalizedFrame kb) (D : MixedChartData A.F)
  (i : D.ι) (q : LocalPresentation kb A.K) (ζ : TubeTiltPoint Vp A) (a : Fin q.N → O) (ψ : MvPowerSeries (Fin q.N) O →+* O),
  (∀ x ∈ D.A i, ∃ c : O, HasValue Vp ζ.1 x c) → (∀ f ∈ D.A i, HasCoeffsIn (D.A i : Set A.K) (q.τ f)) → q.T = D.T →
  (∀ t, HasValue Vp ζ.1 D.T t → t ≠ 0 ∧ Vp.v t < 1) → (∀ l, Vp.v (a l) < 1) → IsPowerSeriesEval Vp a ψ →
  ∃ ζ' : TubeTiltPoint Vp A, IsOpenMove Vp (D.A i) q ζ.1 ζ'.1 ∧
    ∀ f ∈ D.A i, ∀ F : MvPowerSeries (Fin q.N) O,
      (∀ d (hd : coeff d (q.τ f) ∈ ζ.1.R), ζ.1.η ⟨coeff d (q.τ f), hd⟩ = algebraMap O (FractionRing O) (coeff d F)) →
      HasValue Vp ζ'.1 f (ψ F)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence
