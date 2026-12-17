import Desingularization.SemistableReduction.LevelSubgroups.NotWoundOfInfinite
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Desingularization.SemistableReduction.AnalyticFrames.TruncatedExponential

namespace TruncatedExponential

lemma eq_one_of_isUnitriangular_of_eq_mul_self {m : ℕ} {R : Type*} [CommRing R] (x : Matrix (Fin m) (Fin m) R) (hx : IsUnitriangular x)
    (h : x = x * x) : x = 1 := by
  have hdet : x.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular x (fun i j hij => hx.2 i j hij)]
    simp [hx.1]
  have hu : IsUnit x := (Matrix.isUnit_iff_isUnit_det x).mpr (by rw [hdet]; exact isUnit_one)
  exact (hu.mul_left_cancel (by rw [mul_one]; exact h)).symm

lemma additivePolyEval_zero (p : ℕ) [Fact p.Prime] {E : Type u} [Field E] {N : ℕ} (χ : Fin N → Polynomial E) :
    additivePolyEval p (R := E) χ 0 = 0 := by
  unfold additivePolyEval
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Polynomial.sum_def]
  refine Finset.sum_eq_zero fun n _ => ?_
  simp [zero_pow (pow_ne_zero n (Fact.out : p.Prime).ne_zero)]

end TruncatedExponential

end Desingularization.SemistableReduction.AnalyticFrames
