import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithReduction
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ReesSpecialization
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltUniformizerSeminorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem isUnitIn_top {x : K} (hx : x ≠ 0) : IsUnitIn (⊤ : Subalgebra Λ K) x :=
  ⟨Algebra.mem_top, hx, Algebra.mem_top⟩

theorem toFun_ne_zero_of_point_eq_top (w : LocalSeminorm Λ K) (hw : w.R = ⊤) {x : K} (hx : x ≠ 0) : w.v x ≠ 0 := by
  intro h
  have h2 := (w.supp x (by rw [hw]; exact Algebra.mem_top)).1 h
  rw [hw] at h2
  exact h2 (isUnitIn_top hx)

theorem toFun_zero (w : LocalSeminorm Λ K) : w.v 0 = 0 :=
  (w.supp 0 (zero_mem _)).2 fun hu => hu.2.1 rfl

theorem toFun_pow_of_point_eq_top (w : LocalSeminorm Λ K) (hw : w.R = ⊤) (x : K) (n : ℕ) : w.v (x ^ n) = w.v x ^ n := by
  induction n with
  | zero => simp [w.one]
  | succ n ih =>
    rw [pow_succ, w.mul _ (by rw [hw]; exact Algebra.mem_top) _ (by rw [hw]; exact Algebra.mem_top),
      ih, pow_succ]

theorem toFun_sum_le_of_point_eq_top (w : LocalSeminorm Λ K) (hw : w.R = ⊤) {ι : Type*} (s : Finset ι) (g : ι → K) {t : ℝ}
    (ht : 0 ≤ t) (h : ∀ i ∈ s, w.v (g i) ≤ t) : w.v (∑ i ∈ s, g i) ≤ t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [toFun_zero w, ht]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (w.add _ (by rw [hw]; exact Algebra.mem_top) _ (by rw [hw]; exact Algebra.mem_top)).trans
      (max_le (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltUniformizerSeminorm
