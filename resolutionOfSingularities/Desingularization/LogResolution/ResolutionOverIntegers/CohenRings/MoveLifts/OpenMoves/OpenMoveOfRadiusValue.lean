import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.FormallyUnramifiedCongruence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TorsorAlgebraReduction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MovesAndReductions
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def ExistsOpenMoveOfRadiusValue (Vp : PerfectCompleteValuation p O) : Prop := ∀ (kb : Type u) [Field kb] (A : Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LocalizedFrame kb)
  (D : MixedChartData A.F) (i : D.ι) (q : LocalPresentation kb A.K) (ζ : TubeTiltPoint Vp A) (a : Fin q.N → O) (ψ : MvPowerSeries (Fin q.N) O →+* O),
  (∀ x ∈ D.A i, ∃ c : O, HasValue Vp ζ.1 x c) → (∀ f ∈ D.A i, HasCoeffsIn (D.A i : Set A.K) (q.τ f)) →
  (∀ F : MvPowerSeries (Fin q.N) O,
    (∀ d (hd : coeff d (q.τ D.T) ∈ ζ.1.R), ζ.1.η ⟨coeff d (q.τ D.T), hd⟩ = algebraMap O (FractionRing O) (coeff d F)) →
    ψ F ≠ 0 ∧ Vp.v (ψ F) < 1) →
  (∀ l, Vp.v (a l) < 1) → IsPowerSeriesEval Vp a ψ →
  ∃ ζ' : TubeTiltPoint Vp A, IsOpenMove Vp (D.A i) q ζ.1 ζ'.1 ∧
    ∀ f ∈ D.A i, ∀ F : MvPowerSeries (Fin q.N) O,
      (∀ d (hd : coeff d (q.τ f) ∈ ζ.1.R), ζ.1.η ⟨coeff d (q.τ f), hd⟩ = algebraMap O (FractionRing O) (coeff d F)) →
      HasValue Vp ζ'.1 f (ψ F)

def ExistsReduction (Vp : PerfectCompleteValuation p O) : Prop := ∀ {n : ℕ} (S : Type u) [CommRing S] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (J : Finset (Fin n))
  (r' : ℕ) (j : S →+* WittVector p O) (τ₀ ξ : Fin n → O) (ξe : Fin r' → O),
  J ⊆ C.xs → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift Vp C j τ₀ → IsAdmissible Vp C τ₀ ξ → (∀ e, Vp.v (ξe e) = 1) →
  ∃ ρ : TorsorAlgebra p C J r' →+* O ⧸ Ideal.span {admissibleMonomial C ξ}, IsReductionOnTorsorAlgebra C J j ξ ξe (admissibleMonomial C ξ) ρ

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence
