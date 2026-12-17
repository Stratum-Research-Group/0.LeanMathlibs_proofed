import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MoveBallInvariance
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.PrincipalMonomialNormOnClosedBall
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
universe u
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

abbrev MonotoneOnBalls : Prop := MonomialNormConstantOnBall Λ p κ red s t φ

theorem monotoneOnBalls_of_finiteNormalization (hFN : FiniteNormalization Λ) (hP : TiltIdealTransfer.CoordIsUnitOrPrime Λ) : MonotoneOnBalls Λ p κ red s t φ := by
  intro hB K K' _ _ _ _ _ _ _ _ F₀ N l X' V _ O _ _ _ Vp _ _ hS P Q r J _ hr hQ hJ
  exact TiltIdealTransfer.ClosedUnitBall.untiltIdealNorm_eq_of_inBall (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.modelProperties Λ hB hFN)
    (TiltIdealTransfer.monomialEqUnitMulCoordProd_of_coordIsUnitOrPrime Λ hP) X'.F V hS.2.2.2 P r J hr hJ Q hQ
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
