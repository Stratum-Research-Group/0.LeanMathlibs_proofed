import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.GeneratedByMonomials
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.UnitWeightDivisibility
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.MonomialGeneration
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart
universe u


section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K'']
variable {p ee : ℕ} [Fact p.Prime] {T : K''} {E : Subalgebra k K''} {r : ℕ} {f : K'} (H : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.HomogeneousCoordinates (K' := K') p ee T E r f)

theorem homogeneousUnitWeight_dvd_of_isUnitIn {u : K''} (hu : IsUnitIn E u) {l : ℤ} (hl : HasWeight (K' := K') T l u) : (H.w : ℤ) ∣ l := by
  by_contra hw
  obtain ⟨a, -, hm, ha⟩ := H.res l u hu.1 hl
  rw [ha hw, zero_mul, sub_zero] at hm
  apply one_not_mem_coordinateIdealSet H
  have h1 := mul_mem_coordinateIdealSet H hu.2.2 hm
  rwa [inv_mul_cancel₀ hu.2.1] at h1

theorem exponentWeight_add_unitExponent_div_and_isUnitIn (hT : T ≠ 0) {l0 : ℤ} {g : K''} {m : Desingularization.LogResolution.Torification.ExponentLattice H.s H.cc} (hg : HasWeight (K' := K') T l0 g)
    (hu : IsUnitIn E (g / character H m)) :
    exponentWeight H (m + unitExponent H ((l0 - exponentWeight H m) / H.w)) = l0 ∧ IsUnitIn E (g / character H (m + unitExponent H ((l0 - exponentWeight H m) / H.w))) := by
  have hw : HasWeight (K' := K') T (l0 + -exponentWeight H m) (g / character H m) := by
    rw [div_eq_mul_inv]
    exact Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.hasWeight_mul hT hg (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.hasWeight_inv (hasWeight_character H hT m))
  have hd := homogeneousUnitWeight_dvd_of_isUnitIn H hu hw
  rw [← sub_eq_add_neg] at hd
  refine ⟨?_, ?_⟩
  · rw [map_add, exponentWeight_unitExponent, Int.ediv_mul_cancel hd]
    ring
  · have e : g / character H (m + unitExponent H ((l0 - exponentWeight H m) / H.w)) = (g / character H m) * H.ν ^ (-((l0 - exponentWeight H m) / H.w)) := by
      rw [character_add, character_unitExponent, zpow_neg]
      field_simp
    rw [e]
    exact Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartLocalization.isUnitIn_mul hu (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.isUnitIn_zpow H.ν_unit _)

theorem character_mk_zero (a : Fin H.s → ℤ) (n : ℤ) : character H (a, 0, n) = (∏ i, H.x i ^ a i) * H.ν ^ n := by
  simp [character]

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.MonomialGeneration
