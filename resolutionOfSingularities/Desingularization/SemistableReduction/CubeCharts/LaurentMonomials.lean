import Desingularization.SemistableReduction.CubeCharts.CubeChartProperties
import Desingularization.SemistableReduction.PolydiscInvariance.LaurentMonomials
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalStructure
open scoped BigOperators
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u

namespace IsMonomialOfRadicalEqBoundary
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : Desingularization.LogRegularModels.IsUnitIn R a) (hb : Desingularization.LogRegularModels.IsUnitIn R b) : Desingularization.LogRegularModels.IsUnitIn R (a * b) := by
  refine ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, ?_⟩
  rw [mul_inv]
  exact R.mul_mem ha.2.2 hb.2.2

theorem isUnitIn_inv {R : Subalgebra k K} {a : K} (ha : Desingularization.LogRegularModels.IsUnitIn R a) : Desingularization.LogRegularModels.IsUnitIn R a⁻¹ := by
  refine ⟨ha.2.2, inv_ne_zero ha.2.1, ?_⟩
  rw [inv_inv]
  exact ha.1

theorem isUnitIn_pow {R : Subalgebra k K} {a : K} (ha : Desingularization.LogRegularModels.IsUnitIn R a) (n : ℕ) : Desingularization.LogRegularModels.IsUnitIn R (a ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    refine ⟨R.one_mem, one_ne_zero, ?_⟩
    rw [inv_one]
    exact R.one_mem
  | succ n ih =>
    rw [pow_succ]
    exact isUnitIn_mul ih ha

theorem spanIn_subset_radical (R : Subalgebra k K) {b : K} (hb : b ∈ R) : Desingularization.LogRegularModels.spanIn R {b} ⊆ Desingularization.LogRegularModels.radical R {b} := by
  intro y hy
  obtain ⟨r, hr, hy'⟩ := (RegularChartLogCoordCorrespondence.mem_spanIn_singleton_iff R b y).1 hy
  refine ⟨hy' ▸ R.mul_mem hr hb, 1, ?_⟩
  rw [pow_one]
  exact hy

theorem mem_monomials_principalIdeal_of_radical_subset (R : Subalgebra k K) {q b : K} (hq : q ∈ R) (hq0 : q ≠ 0) (hb : b ∈ R)
    (h : Desingularization.LogRegularModels.radical R {b} ⊆ Desingularization.LogRegularModels.radical R {q}) : q ∈ Desingularization.LogRegularModels.monomials (principalIdeal b) R :=
  ⟨hq, hq0, fun _ hy => h (spanIn_subset_radical R hb hy)⟩

theorem laurentMonomial_zero {r : ℕ} (e : Fin r → Kˣ) : RegularChartLogCoordCorrespondence.laurentMonomial e 0 = 1 := by simp [RegularChartLogCoordCorrespondence.laurentMonomial]

theorem laurentMonomial_nsmul {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) (n : ℕ) : RegularChartLogCoordCorrespondence.laurentMonomial e (n • a) = RegularChartLogCoordCorrespondence.laurentMonomial e a ^ n := by
  induction n with
  | zero => rw [zero_smul, laurentMonomial_zero, pow_zero]
  | succ n ih => rw [succ_nsmul, RegularChartLogCoordCorrespondence.laurentMonomial_add, ih, pow_succ]

end IsMonomialOfRadicalEqBoundary
end Desingularization.SemistableReduction.CubeTranslations
