import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.GaussNormSeminorm
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DiskConnectedness
open Polynomial

section
variable {R : Type*} [CommRing R]

noncomputable def targetSpace (f : R[X]) : R[X][X] :=
  ∑ i ∈ Finset.range (f.natDegree + 1), monomial i (hasseDeriv i f)

theorem coeff_taylor (f : R[X]) (k : ℕ) : (targetSpace f).coeff k = hasseDeriv k f := by
  rw [targetSpace, finsetSum_coeff]
  simp only [coeff_monomial_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [hasseDeriv_eq_zero_of_lt_natDegree]; simp at h; omega

theorem taylor_mul (f g : R[X]) : targetSpace (f * g) = targetSpace f * targetSpace g := by
  apply Polynomial.ext
  intro k
  rw [coeff_taylor, coeff_mul, hasseDeriv_mul]
  simp only [coeff_taylor]

theorem taylor_add (f g : R[X]) : targetSpace (f + g) = targetSpace f + targetSpace g := by
  apply Polynomial.ext
  intro k
  simp [coeff_taylor, coeff_add]

end

section
variable {R S : Type*} [CommRing R] [CommRing S] (ι : R[X] →+* S) (v : S → ℝ) (r : ℝ)

noncomputable def group (f : R[X]) : ℝ := generator (fun h => v (ι h)) r (targetSpace f)

variable {ι v r}

theorem SeminormData.comp (hv : SeminormData v) : SeminormData (fun h : R[X] => v (ι h)) where
  zero := by simp [hv.zero]
  nonneg _ := hv.nonneg _
  mul a b := by simp [hv.mul]
  na a b := by simpa using hv.na _ _
  neg a := by simp [hv.neg]

theorem diskNorm_mul (hv : SeminormData v) (hr : 0 ≤ r) (f g : R[X]) :
    group ι v r (f * g) = group ι v r f * group ι v r g := by
  simp only [group, taylor_mul]; exact gaussNorm_mul hv.comp hr _ _

theorem diskNorm_add_le (hv : SeminormData v) (hr : 0 ≤ r) (f g : R[X]) :
    group ι v r (f + g) ≤ max (group ι v r f) (group ι v r g) := by
  simp only [group, taylor_add]; exact gaussNorm_add_le hv.comp hr _ _

theorem le_diskNorm (hv : SeminormData v) (hr : 0 ≤ r) (f : R[X]) (i : ℕ) :
    v (ι (hasseDeriv i f)) * r ^ i ≤ group ι v r f := by
  have := le_gaussNorm (v := fun h => v (ι h)) (SeminormData.comp (ι := ι) hv) hr (targetSpace f) i
  rwa [coeff_taylor] at this

theorem diskNorm_le (f : R[X]) {M : ℝ} (h : ∀ i, v (ι (hasseDeriv i f)) * r ^ i ≤ M) :
    group ι v r f ≤ M :=
  gaussNorm_le fun i => by rw [coeff_taylor]; exact h i

theorem diskNorm_zero (hv : SeminormData v) (f : R[X]) : group ι v 0 f = v (ι f) := by
  apply le_antisymm
  · refine diskNorm_le f fun i => ?_
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [hasseDeriv_zero']
    · rw [zero_pow (by omega), mul_zero]; exact hv.nonneg _
  · simpa [hasseDeriv_zero'] using le_diskNorm (ι := ι) hv le_rfl f 0

theorem diskNorm_C (hv : SeminormData v) (hr : 0 ≤ r) (b : R) : group ι v r (C b) = v (ι (C b)) := by
  apply le_antisymm
  · refine diskNorm_le _ fun i => ?_
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [hasseDeriv_zero']
    · rw [hasseDeriv_C i b hi, map_zero, hv.zero, zero_mul]; exact hv.nonneg _
  · simpa [hasseDeriv_zero'] using le_diskNorm (ι := ι) hv hr (C b) 0

theorem diskNorm_X_sub (hv : SeminormData v) (hv1 : v 1 = 1) (hr : 0 ≤ r) (c : R) :
    group ι v r (X - C c) = max (v (ι (X - C c))) r := by
  have h1 : hasseDeriv 1 (X - C c : R[X]) = 1 := by
    rw [hasseDeriv_one', derivative_sub, derivative_X, derivative_C, sub_zero]
  apply le_antisymm
  · refine diskNorm_le _ fun i => ?_
    rcases i with _ | _ | i
    · simp [hasseDeriv_zero']
    · rw [h1, map_one, hv1]; simp
    · rw [map_sub, hasseDeriv_X _ (by omega), hasseDeriv_C _ c (by omega), sub_zero, map_zero,
        hv.zero, zero_mul]
      exact le_max_of_le_right hr
  · refine max_le ?_ ?_
    · have := le_diskNorm (ι := ι) hv hr (X - C c) 0
      rwa [hasseDeriv_zero', pow_zero, mul_one] at this
    · have := le_diskNorm (ι := ι) hv hr (X - C c) 1
      rwa [h1, map_one, hv1, pow_one, one_mul] at this

theorem diskNorm_sum_le (hv : SeminormData v) (hr : 0 ≤ r) {κ : Type*} (s : Finset κ) (h : κ → R[X]) {M : ℝ}
    (hM : 0 ≤ M) (hh : ∀ i ∈ s, group ι v r (h i) ≤ M) : group ι v r (∑ i ∈ s, h i) ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact diskNorm_le _ fun i => by simp [hv.zero, hM]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (diskNorm_add_le hv hr _ _).trans
      (max_le (hh a (by simp)) (ih fun i hi => hh i (by simp [hi])))

theorem diskNorm_pow (hv : SeminormData v) (hv1 : v 1 = 1) (hr : 0 ≤ r) (f : R[X]) (n : ℕ) :
    group ι v r (f ^ n) = group ι v r f ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, ← C_1, diskNorm_C hv hr, map_one, map_one, hv1]
  | succ n ih => rw [pow_succ, diskNorm_mul hv hr, ih, pow_succ]

end
end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DiskConnectedness
