import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.HomogeneousDataAway
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightedMonomials
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.HomogeneousCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousCoordinates
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.MonomialGeneration
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators (hasWeight_mul hasWeight_prod hasWeight_zpow zpow_mem_of_isUnitIn zpow_mem_of_nonneg)
universe u

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K'']
variable {p ee : ℕ} [Fact p.Prime] {T : K''} {E : Subalgebra k K''} {r : ℕ} {f : K'} (H : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.HomogeneousCoordinates (K' := K') p ee T E r f)

def exponentWeight : Desingularization.LogResolution.Torification.ExponentLattice H.s H.cc →+ ℤ where
  toFun m := (∑ i, m.1 i * H.dx i) + (∑ j, m.2.1 j * H.freeCoordWeight j) + m.2.2 * H.w
  map_zero' := by simp
  map_add' a b := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring

theorem exponentWeight_apply (m : Desingularization.LogResolution.Torification.ExponentLattice H.s H.cc) :
    exponentWeight H m = (∑ i, m.1 i * H.dx i) + (∑ j, m.2.1 j * H.freeCoordWeight j) + m.2.2 * H.w := rfl

noncomputable def character (m : Desingularization.LogResolution.Torification.ExponentLattice H.s H.cc) : K'' :=
  (∏ i, H.x i ^ m.1 i) * (∏ j, H.y j ^ m.2.1 j) * H.ν ^ m.2.2

theorem boundaryCoord_ne_zero (i : Fin H.s) : H.x i ≠ 0 := (H.x_mem i).2
theorem freeCoord_ne_zero (j : Fin H.cc) : H.y j ≠ 0 := (H.y_mem j).2
theorem homogeneousUnit_ne_zero : H.ν ≠ 0 := H.ν_unit.2.1

theorem character_zero : character H 0 = 1 := by simp [character]

theorem character_add (a b : Desingularization.LogResolution.Torification.ExponentLattice H.s H.cc) : character H (a + b) = character H a * character H b := by
  simp only [character, Prod.fst_add, Prod.snd_add, Pi.add_apply]
  rw [zpow_add₀ (homogeneousUnit_ne_zero H)]
  have h1 : ∏ i, H.x i ^ (a.1 i + b.1 i) = (∏ i, H.x i ^ a.1 i) * ∏ i, H.x i ^ b.1 i := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => zpow_add₀ (boundaryCoord_ne_zero H i) _ _
  have h2 : ∏ j, H.y j ^ (a.2.1 j + b.2.1 j) = (∏ j, H.y j ^ a.2.1 j) * ∏ j, H.y j ^ b.2.1 j := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun j _ => zpow_add₀ (freeCoord_ne_zero H j) _ _
  rw [h1, h2]; ring

theorem character_ne_zero (a : Desingularization.LogResolution.Torification.ExponentLattice H.s H.cc) : character H a ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero ?_ ?_) (zpow_ne_zero _ (homogeneousUnit_ne_zero H))
  · exact Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (boundaryCoord_ne_zero H i)
  · exact Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (freeCoord_ne_zero H j)

theorem hasWeight_character (hT : T ≠ 0) (a : Desingularization.LogResolution.Torification.ExponentLattice H.s H.cc) : HasWeight (K' := K') T (exponentWeight H a) (character H a) := by
  rw [exponentWeight_apply]
  refine hasWeight_mul hT (hasWeight_mul hT ?_ ?_) ?_
  · exact hasWeight_prod hT _ _ _ fun i _ => hasWeight_zpow (H.x_wt i) _
  · exact hasWeight_prod hT _ _ _ fun j _ => hasWeight_zpow (H.y_wt j) _
  · exact hasWeight_zpow H.ν_wt _

theorem character_mem {E' : Subalgebra k K''} (hE : E ≤ E') {a : Desingularization.LogResolution.Torification.ExponentLattice H.s H.cc}
    (ha : a ∈ Desingularization.LogResolution.Torification.extendedMonoid (positiveOrthant H.s) H.cc) : character H a ∈ E' := by
  refine E'.mul_mem (E'.mul_mem ?_ ?_) (zpow_mem_of_isUnitIn (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartLocalization.isUnitIn_of_le hE H.ν_unit) _)
  · exact E'.prod_mem fun i _ => zpow_mem_of_nonneg (hE (H.x_mem i).1) (ha.1 i)
  · exact E'.prod_mem fun j _ => zpow_mem_of_nonneg (hE (H.y_mem j).1) (ha.2 j)

def singleExponentX (i : Fin H.s) : Desingularization.LogResolution.Torification.ExponentLattice H.s H.cc := (Pi.single i 1, 0, 0)
def unitExponent (n : ℤ) : Desingularization.LogResolution.Torification.ExponentLattice H.s H.cc := (0, 0, n)

theorem character_singleExponentX (i : Fin H.s) : character H (singleExponentX H i) = H.x i := by
  simp [character, singleExponentX, Pi.single_apply]

theorem character_unitExponent (n : ℤ) : character H (unitExponent H n) = H.ν ^ n := by
  simp [character, unitExponent]

theorem exponentWeight_unitExponent (n : ℤ) : exponentWeight H (unitExponent H n) = n * H.w := by
  simp [exponentWeight_apply, unitExponent]

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.MonomialGeneration
