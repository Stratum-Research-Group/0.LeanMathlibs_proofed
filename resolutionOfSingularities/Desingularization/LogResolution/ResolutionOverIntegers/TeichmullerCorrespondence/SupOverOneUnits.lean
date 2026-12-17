import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousClosureAndOneUnitsSup
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.OneUnitsWeightedSums
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FractionFieldNormTransfer
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupremumOverUnits
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart NNReal

def valuationOfMulUltrametric {K : Type*} [Field K] (f : K → ℝ≥0) (hmul : ∀ a b, f (a * b) = f a * f b)
    (hadd : ∀ a b, f (a + b) ≤ max (f a) (f b)) (hz : ∀ z, f z = 0 ↔ z = 0) : Valuation K ℝ≥0 where
  toFun := f
  map_zero' := (hz 0).2 rfl
  map_one' := by
    have h := hmul 1 1
    rw [one_mul] at h
    have h1 : f 1 ≠ 0 := fun h0 => one_ne_zero ((hz 1).1 h0)
    exact (mul_eq_left₀ h1).1 h.symm
  map_mul' := hmul
  map_add_le_max' := hadd

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupremumOverUnits
