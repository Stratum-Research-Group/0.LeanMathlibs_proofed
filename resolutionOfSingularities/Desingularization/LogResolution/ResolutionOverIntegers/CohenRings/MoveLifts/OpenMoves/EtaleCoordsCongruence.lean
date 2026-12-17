import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.OpenMoves.FormallyUnramifiedCongruence
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def EqOfEtaleCoordsOfCongModLtOne (Vp : PerfectCompleteValuation p O) : Prop := ∀ (kb K : Type u) [Field kb] [CharP kb p] [Field K] [Algebra kb K]
  (A : Subalgebra kb K) {r : ℕ} (C : MixedCoordinates K r) (φ φ' : A →+* O), MixedCoordsIsPBasisOfChart A C →
  (∀ a (h : C.allCoords a ∈ A), φ ⟨C.allCoords a, h⟩ = φ' ⟨C.allCoords a, h⟩) →
  (∃ ϖ : O, Vp.v ϖ < 1 ∧ ∀ x, φ x - φ' x ∈ Ideal.span {ϖ}) → φ = φ'

def PullbackPullbackEq : Prop := ∀ (Λ KV : Type u) [CommRing Λ] [Field KV] [Algebra Λ KV] (X V : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace Λ KV) (π : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf Λ KV)
  (R : Subalgebra Λ KV), R ∈ V → Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback V (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback X π) R = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback X π R

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveBallCorrespondence
