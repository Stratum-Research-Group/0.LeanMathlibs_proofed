import Desingularization.WeakFactorization.QuotientsAsBlowups.BlowupChartPredicates
import Desingularization.SemistableReduction.SeriesFamilies.MuWeight
import Desingularization.SemistableReduction.SeriesFamilies.LaurentEvaluationCoefficients
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.QuotientsAsBlowups
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization LaurentPolynomial

universe u

namespace WeightedIntegrality

variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

def IntegralWithWeight (T0 : Subalgebra k K) (c : K) (s : ℤ) (N : ℕ) (d : ℤ) (a : K) : Prop :=
  IsIntegral T0 (a ^ N * c ^ (-(d * s)))

variable {T0 : Subalgebra k K} {c : K} {s : ℤ} {N : ℕ}

theorem isIntegral_of_mem {x : K} (hx : x ∈ T0) : IsIntegral T0 x := by
  exact isIntegral_algebraMap (x := (⟨x, hx⟩ : T0))

theorem integralWithWeight_zero (hN : 0 < N) (d : ℤ) : IntegralWithWeight T0 c s N d 0 := by
  unfold IntegralWithWeight
  rw [zero_pow hN.ne', zero_mul]
  exact isIntegral_zero

theorem integralWithWeight_add (hN : 0 < N) {d : ℤ} {a b : K} (ha : IntegralWithWeight T0 c s N d a) (hb : IntegralWithWeight T0 c s N d b) :
    IntegralWithWeight T0 c s N d (a + b) := by
  unfold IntegralWithWeight at *
  rw [add_pow, Finset.sum_mul]
  refine IsIntegral.sum _ (fun m hm => ?_)
  have hmN : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmN
  have hw : IsIntegral T0 (a ^ m * b ^ k * c ^ (-(d * s))) := by
    refine IsIntegral.of_pow hN ?_
    have key : (a ^ m * b ^ k * c ^ (-(d * s))) ^ (m + k) =
        (a ^ (m + k) * c ^ (-(d * s))) ^ m * (b ^ (m + k) * c ^ (-(d * s))) ^ k := by
      generalize c ^ (-(d * s)) = C
      ring
    rw [key]
    exact (ha.pow m).mul (hb.pow k)
  have hch : IsIntegral T0 (((m + k).choose m : ℕ) : K) := by
    rw [← map_natCast (algebraMap T0 K)]
    exact isIntegral_algebraMap
  have e : a ^ m * b ^ (m + k - m) * (((m + k).choose m : ℕ) : K) * c ^ (-(d * s)) =
      (((m + k).choose m : ℕ) : K) * (a ^ m * b ^ k * c ^ (-(d * s))) := by
    rw [Nat.add_sub_cancel_left]
    ring
  rw [e]
  exact hch.mul hw

theorem integralWithWeight_sum (hN : 0 < N) {ι : Type*} (S : Finset ι) {d : ℤ} (f : ι → K)
    (h : ∀ i ∈ S, IntegralWithWeight T0 c s N d (f i)) : IntegralWithWeight T0 c s N d (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using integralWithWeight_zero (T0 := T0) (c := c) (s := s) hN d
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact integralWithWeight_add hN (h i (Finset.mem_insert_self i S))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem integralWithWeight_mul (hc : c ≠ 0) {d e : ℤ} {a b : K} (ha : IntegralWithWeight T0 c s N d a) (hb : IntegralWithWeight T0 c s N e b) :
    IntegralWithWeight T0 c s N (d + e) (a * b) := by
  unfold IntegralWithWeight at *
  have e : (a * b) ^ N * c ^ (-((d + e) * s)) = (a ^ N * c ^ (-(d * s))) * (b ^ N * c ^ (-(e * s))) := by
    rw [show -((d + e) * s) = -(d * s) + -(e * s) by ring, zpow_add₀ hc]
    ring
  rw [e]
  exact ha.mul hb

theorem integralWithWeight_algebraMap (r : k) : IntegralWithWeight T0 c s N 0 (algebraMap k K r) := by
  unfold IntegralWithWeight
  rw [zero_mul, neg_zero, zpow_zero, mul_one, ← map_pow]
  exact isIntegral_of_mem (T0.algebraMap_mem _)

end WeightedIntegrality
end Desingularization.WeakFactorization.QuotientsAsBlowups
