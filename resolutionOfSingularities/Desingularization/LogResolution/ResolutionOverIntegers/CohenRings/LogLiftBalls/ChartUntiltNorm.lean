import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.FormalExpansionChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

open NNReal Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

namespace ChartDistanceCongr

noncomputable def constantCoeffAlgHom (n : ℕ) : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O :=
  { (MvPowerSeries.constantCoeff : MvPowerSeries (Fin n) (WittVector p O) →+* WittVector p O) with
    commutes' := fun a => by simp [← MvPowerSeries.c_eq_algebraMap] }

theorem constantCoeffAlgHom_apply (n : ℕ) (f : MvPowerSeries (Fin n) (WittVector p O)) :
    constantCoeffAlgHom n f = MvPowerSeries.constantCoeff f := rfl

theorem constantCoeffAlgHom_isOpenUnitBallPoint (V : PerfectCompleteValuation p O) (n : ℕ) : IsOpenUnitBallPoint V (0 : Fin n → O) (constantCoeffAlgHom n) := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · simp
  · rw [constantCoeffAlgHom_apply]; simp

end ChartDistanceCongr

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
