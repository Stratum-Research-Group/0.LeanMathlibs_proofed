import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltNormTeichmullerDifference
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Mathlib.RingTheory.Unramified.Finite
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithGenerators
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SameCenterUnderTilt

open NNReal

theorem max_eq_max_mul_of_max_div_eq (X Y P E c : ℝ≥0) (hc : 0 < c) (hP : P ≤ E) (h : max (X / c) P = max (Y / c) P) :
    max X (E * c) = max Y (E * c) := by
  have h2 : max (X / c) E = max (Y / c) E := by
    calc max (X / c) E = max (max (X / c) P) E := by rw [max_assoc, max_eq_right hP]
      _ = max (max (Y / c) P) E := by rw [h]
      _ = max (Y / c) E := by rw [max_assoc, max_eq_right hP]
  have hc0 := hc.ne'
  have key : ∀ Z : ℝ≥0, max Z (E * c) = c * max (Z / c) E := fun Z => by
    rw [mul_max_of_nonneg _ _ hc.le]
    have : c * (Z / c) = Z := by field_simp
    rw [this, mul_comm]
  rw [key X, key Y, h2]

theorem lt_iff_lt_of_max_eq {x y k r : ℝ} (h : max x k = max y k) (hk : k < r) : x < r ↔ y < r := by
  constructor <;> intro hx
  · exact (le_max_left y k).trans_lt (by rw [← h]; exact max_lt hx hk)
  · exact (le_max_left x k).trans_lt (by rw [h]; exact max_lt hx hk)

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SameCenterUnderTilt
