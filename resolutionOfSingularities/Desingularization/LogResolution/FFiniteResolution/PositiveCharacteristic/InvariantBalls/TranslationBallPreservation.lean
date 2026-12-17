import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.NormalizationMembership
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.GroupLawSeries
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogBlowupTaylorProperties
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.BallPushProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnitIn_one (R : Subalgebra k K) : IsUnitIn R 1 := ⟨R.one_mem, one_ne_zero, by simp⟩

theorem hasCoeffsIn_add {σ : Type} {S : Subalgebra k K} {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (S : Set K) F)
    (hG : HasCoeffsIn (S : Set K) G) : HasCoeffsIn (S : Set K) (F + G) := fun d => by
  rw [map_add]
  exact S.add_mem (hF d) (hG d)

theorem hasCoeffsIn_X {σ : Type} (S : Subalgebra k K) (j : σ) : HasCoeffsIn (S : Set K) (X j : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_X]
  split_ifs
  · exact S.one_mem
  · exact S.zero_mem

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.BallPushProperties
