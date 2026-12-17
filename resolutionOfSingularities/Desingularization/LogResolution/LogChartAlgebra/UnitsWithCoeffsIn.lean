import Desingularization.LogResolution.LogChartAlgebra.LogCharts
import Desingularization.LogResolution.LogChartAlgebra.DvdMonomial
import Desingularization.LogResolution.LogChartAlgebra.TaylorSpanSingleton
import Desingularization.LogResolution.TorusFamilies.PowerSeriesDeformations
import Desingularization.LogResolution.LogChartAlgebra.LocalizationAxioms
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.BirationalAlgebra.LogCharts
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra
universe u

namespace UnitsWithCoeffs
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem coeffsIn_one (R : Subalgebra k K) {σ : Type} : CoeffsIn (R : Set K) (1 : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_one]
  split_ifs
  · exact R.one_mem
  · exact R.zero_mem

def unitsWithCoeffsIn (R : Subalgebra k K) (σ : Type) : Subgroup (MvPowerSeries σ K)ˣ where
  carrier := {u | CoeffsIn (R : Set K) (u : MvPowerSeries σ K) ∧ CoeffsIn (R : Set K) ((u⁻¹ : (MvPowerSeries σ K)ˣ) : MvPowerSeries σ K)}
  mul_mem' := by
    intro a b ha hb
    refine ⟨?_, ?_⟩
    · rw [Units.val_mul]; exact ContentUnits.coeffsIn_mul R ha.1 hb.1
    · rw [mul_inv_rev, Units.val_mul]; exact ContentUnits.coeffsIn_mul R hb.2 ha.2
  one_mem' := by
    refine ⟨?_, ?_⟩
    · rw [Units.val_one]; exact coeffsIn_one R
    · rw [inv_one, Units.val_one]; exact coeffsIn_one R
  inv_mem' := by
    intro a ha
    exact ⟨ha.2, by rw [inv_inv]; exact ha.1⟩

theorem coeffsIn_C_spanIn (R : Subalgebra k K) {σ : Type} (g : K) :
    CoeffsIn (Desingularization.LogRegularModels.spanIn R {g}) (C g : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_C]
  split_ifs
  · exact Submodule.subset_span rfl
  · exact (Submodule.span R {g}).zero_mem

end UnitsWithCoeffs
end Desingularization.LogResolution.BirationalAlgebra.LogCharts
