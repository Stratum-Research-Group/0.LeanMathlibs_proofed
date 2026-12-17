import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.UntiltFieldNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RelativeLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTauData
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.ThetaReduction
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftExistence
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.GradedLocalTau
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SeminormPoint
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverBaseCriteria
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltPointOfChartLift
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdjoinInverse
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogBlowupProperties
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.NaturalLifts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.IdentityPrinciple
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.SeparatedSpace
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization NNReal
universe u

namespace UntiltFieldNorm
section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O}

theorem v_prod_pow_mul_pow_congr {n : ℕ} (s : Finset (Fin n)) (τ τ' : Fin n → O) (hτ : ∀ i ∈ s, V.v (τ' i) = V.v (τ i))
    (kk : Fin n → ℕ) (hk : ∀ i, i ∉ s → kk i = 0) (c : O) (kb : ℕ) :
    V.v ((∏ i, τ' i ^ kk i) * c ^ kb) = V.v ((∏ i, τ i ^ kk i) * c ^ kb) := by
  rw [map_mul, map_mul, map_prod, map_prod]
  congr 1
  refine Finset.prod_congr rfl (fun i _ => ?_)
  by_cases hi : i ∈ s
  · rw [map_pow, map_pow, hτ i hi]
  · rw [hk i hi, pow_zero, pow_zero]

theorem v_eq_of_mul_eq {z z' D D' N N' : O} (hz : z * D = N) (hz' : z' * D' = N') (hD : V.v D' = V.v D) (hN : V.v N' = V.v N)
    (h0 : V.v D ≠ 0) : V.v z' = V.v z := by
  have e1 := congrArg V.v hz
  have e2 := congrArg V.v hz'
  rw [map_mul] at e1 e2
  rw [hD, hN, ← e1] at e2
  exact mul_right_cancel₀ h0 e2

end
end UntiltFieldNorm
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
