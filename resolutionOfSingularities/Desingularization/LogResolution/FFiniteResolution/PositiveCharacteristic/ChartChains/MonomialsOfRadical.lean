import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.CubeCoordinateDataConditions
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.LogCoordinates
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogBlowupTaylorProperties
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

namespace MonomialOfRadicalEqBoundary
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) := by
  refine ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, ?_⟩
  rw [mul_inv]
  exact R.mul_mem ha.2.2 hb.2.2

theorem isUnitIn_inv {R : Subalgebra k K} {a : K} (ha : IsUnitIn R a) : IsUnitIn R a⁻¹ := by
  refine ⟨ha.2.2, inv_ne_zero ha.2.1, ?_⟩
  rw [inv_inv]
  exact ha.1

theorem isUnitIn_pow {R : Subalgebra k K} {a : K} (ha : IsUnitIn R a) (n : ℕ) : IsUnitIn R (a ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    refine ⟨R.one_mem, one_ne_zero, ?_⟩
    rw [inv_one]
    exact R.one_mem
  | succ n ih =>
    rw [pow_succ]
    exact isUnitIn_mul ih ha

theorem spanIn_singleton_subset_radicalIn (R : Subalgebra k K) {b : K} (hb : b ∈ R) : spanIn R {b} ⊆ radicalIn R {b} := by
  intro y hy
  obtain ⟨r, hr, hy'⟩ := (RegularChartLogCoord.mem_spanIn_singleton R b y).1 hy
  refine ⟨hy' ▸ R.mul_mem hr hb, 1, ?_⟩
  rw [pow_one]
  exact hy

theorem mem_monomials_of_radical_subset (R : Subalgebra k K) {q b : K} (hq : q ∈ R) (hq0 : q ≠ 0) (hb : b ∈ R)
    (h : radicalIn R {b} ⊆ radicalIn R {q}) : q ∈ monomials (principalIdeal b) R :=
  ⟨hq, hq0, fun _ hy => h (spanIn_singleton_subset_radicalIn R hb hy)⟩

theorem monomial_zero {r : ℕ} (e : Fin r → Kˣ) : RegularChartLogCoord.laurentMonomial e 0 = 1 := by
  simp [RegularChartLogCoord.laurentMonomial]

theorem monomial_nsmul {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) (n : ℕ) :
    RegularChartLogCoord.laurentMonomial e (n • a) = RegularChartLogCoord.laurentMonomial e a ^ n := by
  induction n with
  | zero => rw [zero_smul, monomial_zero, pow_zero]
  | succ n ih => rw [succ_nsmul, RegularChartLogCoord.laurentMonomial_add, ih, pow_succ]

end MonomialOfRadicalEqBoundary
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
