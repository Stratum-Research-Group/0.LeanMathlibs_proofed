import Desingularization.CompleteValuedFields.GaussNorm

namespace Desingularization.NonarchimedeanAnalysis.DiscSeminorms
open Polynomial

section
variable {R : Type*} [CommRing R]

noncomputable def taylorExpansion (f : R[X]) : R[X][X] :=
  ∑ i ∈ Finset.range (f.natDegree + 1), monomial i (hasseDeriv i f)

theorem coeff_taylorExpansion (f : R[X]) (k : ℕ) : (taylorExpansion f).coeff k = hasseDeriv k f := by
  rw [taylorExpansion, finsetSum_coeff]
  simp only [coeff_monomial_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [hasseDeriv_eq_zero_of_lt_natDegree]; simp at h; omega

theorem taylorExpansion_mul (f g : R[X]) : taylorExpansion (f * g) = taylorExpansion f * taylorExpansion g := by
  apply Polynomial.ext
  intro k
  rw [coeff_taylorExpansion, coeff_mul, hasseDeriv_mul]
  simp only [coeff_taylorExpansion]

theorem taylorExpansion_add (f g : R[X]) : taylorExpansion (f + g) = taylorExpansion f + taylorExpansion g := by
  apply Polynomial.ext
  intro k
  simp [coeff_taylorExpansion, coeff_add]

end

section
variable {R S : Type*} [CommRing R] [CommRing S] (ι : R[X] →+* S) (v : S → ℝ) (r : ℝ)

noncomputable def seminormOfRadius (f : R[X]) : ℝ := gaussNorm (fun h => v (ι h)) r (taylorExpansion f)

variable {ι v r}

theorem IsMulUltrametricSeminorm.comp (hv : IsMulUltrametricSeminorm v) : IsMulUltrametricSeminorm (fun h : R[X] => v (ι h)) where
  zero := by simp [hv.zero]
  nonneg _ := hv.nonneg _
  mul a b := by simp [hv.mul]
  na a b := by simpa using hv.na _ _
  neg a := by simp [hv.neg]

theorem seminormOfRadius_mul (hv : IsMulUltrametricSeminorm v) (hr : 0 ≤ r) (f g : R[X]) : seminormOfRadius ι v r (f * g) = seminormOfRadius ι v r f * seminormOfRadius ι v r g := by
  simp only [seminormOfRadius, taylorExpansion_mul]; exact gaussNorm_mul hv.comp hr _ _

theorem seminormOfRadius_add_le (hv : IsMulUltrametricSeminorm v) (hr : 0 ≤ r) (f g : R[X]) :
    seminormOfRadius ι v r (f + g) ≤ max (seminormOfRadius ι v r f) (seminormOfRadius ι v r g) := by
  simp only [seminormOfRadius, taylorExpansion_add]; exact gaussNorm_add_le hv.comp hr _ _

theorem hasseDeriv_mul_pow_le_seminormOfRadius (hv : IsMulUltrametricSeminorm v) (hr : 0 ≤ r) (f : R[X]) (i : ℕ) :
    v (ι (hasseDeriv i f)) * r ^ i ≤ seminormOfRadius ι v r f := by
  have := le_gaussNorm (v := fun h => v (ι h)) (IsMulUltrametricSeminorm.comp (ι := ι) hv) hr (taylorExpansion f) i; rwa [coeff_taylorExpansion] at this

theorem seminormOfRadius_le (f : R[X]) {M : ℝ} (h : ∀ i, v (ι (hasseDeriv i f)) * r ^ i ≤ M) : seminormOfRadius ι v r f ≤ M :=
  gaussNorm_le fun i => by rw [coeff_taylorExpansion]; exact h i

theorem seminormOfRadius_zero (hv : IsMulUltrametricSeminorm v) (f : R[X]) : seminormOfRadius ι v 0 f = v (ι f) := by
  apply le_antisymm
  · refine seminormOfRadius_le f fun i => ?_
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [hasseDeriv_zero']
    · rw [zero_pow (by omega), mul_zero]; exact hv.nonneg _
  · simpa [hasseDeriv_zero'] using hasseDeriv_mul_pow_le_seminormOfRadius (ι := ι) hv le_rfl f 0

theorem seminormOfRadius_C (hv : IsMulUltrametricSeminorm v) (hr : 0 ≤ r) (b : R) : seminormOfRadius ι v r (C b) = v (ι (C b)) := by
  apply le_antisymm
  · refine seminormOfRadius_le _ fun i => ?_
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [hasseDeriv_zero']
    · rw [hasseDeriv_C i b hi, map_zero, hv.zero, zero_mul]; exact hv.nonneg _
  · simpa [hasseDeriv_zero'] using hasseDeriv_mul_pow_le_seminormOfRadius (ι := ι) hv hr (C b) 0

theorem seminormOfRadius_X_sub_C (hv : IsMulUltrametricSeminorm v) (hv1 : v 1 = 1) (hr : 0 ≤ r) (c : R) :
    seminormOfRadius ι v r (X - C c) = max (v (ι (X - C c))) r := by
  have h1 : hasseDeriv 1 (X - C c : R[X]) = 1 := by
    rw [hasseDeriv_one', derivative_sub, derivative_X, derivative_C, sub_zero]
  apply le_antisymm
  · refine seminormOfRadius_le _ fun i => ?_
    rcases i with _ | _ | i
    · simp [hasseDeriv_zero']
    · rw [h1, map_one, hv1]; simp
    · rw [map_sub, hasseDeriv_X _ (by omega), hasseDeriv_C _ c (by omega), sub_zero, map_zero,
        hv.zero, zero_mul]
      exact le_max_of_le_right hr
  · refine max_le ?_ ?_
    · have := hasseDeriv_mul_pow_le_seminormOfRadius (ι := ι) hv hr (X - C c) 0; rwa [hasseDeriv_zero', pow_zero, mul_one] at this
    · have := hasseDeriv_mul_pow_le_seminormOfRadius (ι := ι) hv hr (X - C c) 1; rwa [h1, map_one, hv1, pow_one, one_mul] at this

theorem seminormOfRadius_sum_le (hv : IsMulUltrametricSeminorm v) (hr : 0 ≤ r) {κ : Type*} (s : Finset κ) (h : κ → R[X]) {M : ℝ}
    (hM : 0 ≤ M) (hh : ∀ i ∈ s, seminormOfRadius ι v r (h i) ≤ M) : seminormOfRadius ι v r (∑ i ∈ s, h i) ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact seminormOfRadius_le _ fun i => by simp [hv.zero, hM]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (seminormOfRadius_add_le hv hr _ _).trans (max_le (hh a (by simp)) (ih fun i hi => hh i (by simp [hi])))

theorem seminormOfRadius_pow (hv : IsMulUltrametricSeminorm v) (hv1 : v 1 = 1) (hr : 0 ≤ r) (f : R[X]) (n : ℕ) : seminormOfRadius ι v r (f ^ n) = seminormOfRadius ι v r f ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, ← C_1, seminormOfRadius_C hv hr, map_one, map_one, hv1]
  | succ n ih => rw [pow_succ, seminormOfRadius_mul hv hr, ih, pow_succ]

end
end Desingularization.NonarchimedeanAnalysis.DiscSeminorms
