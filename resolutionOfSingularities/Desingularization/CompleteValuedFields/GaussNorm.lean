import Mathlib

namespace Desingularization.NonarchimedeanAnalysis.DiscSeminorms
open Polynomial

variable {R : Type*} [CommRing R] (v : R → ℝ) (r : ℝ)

structure IsMulUltrametricSeminorm : Prop where
  zero : v 0 = 0
  nonneg : ∀ a, 0 ≤ v a
  mul : ∀ a b, v (a * b) = v a * v b
  na : ∀ a b, v (a + b) ≤ max (v a) (v b)
  neg : ∀ a, v (-a) = v a

noncomputable def gaussNorm (f : R[X]) : ℝ :=
  (Finset.range (f.natDegree + 1)).sup' Finset.nonempty_range_add_one
    (fun i => v (f.coeff i) * r ^ i)

variable {v r}

theorem apply_sum_le_of_forall_le (hv : IsMulUltrametricSeminorm v) {ι : Type*} (s : Finset ι) (l : ι → R) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i ∈ s, v (l i) ≤ M) : v (∑ i ∈ s, l i) ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hv.zero, hM]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hv.na _ _).trans (max_le (h a (by simp)) (ih fun i hi => h i (by simp [hi])))

theorem coeff_mul_pow_nonneg (hv : IsMulUltrametricSeminorm v) (hr : 0 ≤ r) (f : R[X]) (i : ℕ) : 0 ≤ v (f.coeff i) * r ^ i :=
  mul_nonneg (hv.nonneg _) (pow_nonneg hr _)

theorem gaussNorm_nonneg (hv : IsMulUltrametricSeminorm v) (hr : 0 ≤ r) (f : R[X]) : 0 ≤ gaussNorm v r f :=
  (coeff_mul_pow_nonneg hv hr f 0).trans (Finset.le_sup' (fun i => v (f.coeff i) * r ^ i) (by simp))

theorem le_gaussNorm (hv : IsMulUltrametricSeminorm v) (hr : 0 ≤ r) (f : R[X]) (i : ℕ) : v (f.coeff i) * r ^ i ≤ gaussNorm v r f := by
  by_cases hi : i ≤ f.natDegree
  · exact Finset.le_sup' (fun i => v (f.coeff i) * r ^ i) (by simp; omega)
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), hv.zero, zero_mul]; exact gaussNorm_nonneg hv hr f

theorem gaussNorm_le {f : R[X]} {M : ℝ} (h : ∀ i, v (f.coeff i) * r ^ i ≤ M) : gaussNorm v r f ≤ M :=
  Finset.sup'_le _ _ fun i _ => h i

theorem exists_gaussNorm_eq (f : R[X]) : ∃ i, gaussNorm v r f = v (f.coeff i) * r ^ i := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' (Finset.nonempty_range_add_one (n := f.natDegree))
    (fun i => v (f.coeff i) * r ^ i)
  exact ⟨i, hi⟩

theorem exists_least_index_gaussNorm_eq (hv : IsMulUltrametricSeminorm v) (hr : 0 ≤ r) (f : R[X]) :
    ∃ i, gaussNorm v r f = v (f.coeff i) * r ^ i ∧ ∀ j < i, v (f.coeff j) * r ^ j < gaussNorm v r f := by
  classical
  have h : ∃ i, gaussNorm v r f = v (f.coeff i) * r ^ i := exists_gaussNorm_eq f
  refine ⟨Nat.find h, Nat.find_spec h, fun j hj => ?_⟩
  exact lt_of_le_of_ne (le_gaussNorm hv hr f j) fun e => Nat.find_min h hj e.symm

theorem gaussNorm_add_le (hv : IsMulUltrametricSeminorm v) (hr : 0 ≤ r) (f g : R[X]) :
    gaussNorm v r (f + g) ≤ max (gaussNorm v r f) (gaussNorm v r g) := by
  refine gaussNorm_le fun i => ?_
  rw [coeff_add]
  calc v (f.coeff i + g.coeff i) * r ^ i ≤ max (v (f.coeff i)) (v (g.coeff i)) * r ^ i :=
        mul_le_mul_of_nonneg_right (hv.na _ _) (pow_nonneg hr _)
    _ = max (v (f.coeff i) * r ^ i) (v (g.coeff i) * r ^ i) :=
        max_mul_of_nonneg _ _ (pow_nonneg hr _)
    _ ≤ _ := max_le_max (le_gaussNorm hv hr f i) (le_gaussNorm hv hr g i)

theorem gaussNorm_mul_le (hv : IsMulUltrametricSeminorm v) (hr : 0 ≤ r) (f g : R[X]) :
    gaussNorm v r (f * g) ≤ gaussNorm v r f * gaussNorm v r g := by
  refine gaussNorm_le fun k => ?_
  rw [coeff_mul]
  have hM := mul_nonneg (gaussNorm_nonneg hv hr f) (gaussNorm_nonneg hv hr g)
  by_cases hr0 : r ^ k = 0
  · rw [hr0, mul_zero]; exact hM
  have hk : 0 < r ^ k := lt_of_le_of_ne (pow_nonneg hr _) (Ne.symm hr0)
  rw [← le_div_iff₀ hk]
  refine apply_sum_le_of_forall_le hv _ _ (div_nonneg hM hk.le) fun x hx => ?_
  rw [le_div_iff₀ hk, hv.mul, ← (Finset.HasAntidiagonal.mem_antidiagonal.mp hx), pow_add]
  calc v (f.coeff x.1) * v (g.coeff x.2) * (r ^ x.1 * r ^ x.2)
      = (v (f.coeff x.1) * r ^ x.1) * (v (g.coeff x.2) * r ^ x.2) := by ring
    _ ≤ gaussNorm v r f * gaussNorm v r g :=
        mul_le_mul (le_gaussNorm hv hr f _) (le_gaussNorm hv hr g _) (coeff_mul_pow_nonneg hv hr g _) (gaussNorm_nonneg hv hr f)

theorem le_gaussNorm_mul (hv : IsMulUltrametricSeminorm v) (hr : 0 ≤ r) (f g : R[X]) :
    gaussNorm v r f * gaussNorm v r g ≤ gaussNorm v r (f * g) := by
  obtain ⟨i, hi, hli⟩ := exists_least_index_gaussNorm_eq hv hr f
  obtain ⟨j, hj, hlj⟩ := exists_least_index_gaussNorm_eq hv hr g
  rcases (gaussNorm_nonneg hv hr f).eq_or_lt with hf0 | hfp
  · rw [← hf0, zero_mul]; exact gaussNorm_nonneg hv hr _
  rcases (gaussNorm_nonneg hv hr g).eq_or_lt with hg0 | hgp
  · rw [← hg0, mul_zero]; exact gaussNorm_nonneg hv hr _
  refine le_trans (le_of_eq ?_) (le_gaussNorm hv hr (f * g) (i + j))
  rw [coeff_mul, IsNonarchimedean.apply_sum_eq_of_lt (k := (i, j)) _ hv.na hv.neg
    (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl), hi, hj, hv.mul, pow_add]
  · ring
  intro x hx hne
  have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have key : (v (f.coeff x.1) * r ^ x.1) * (v (g.coeff x.2) * r ^ x.2) < gaussNorm v r f * gaussNorm v r g := by
    rcases lt_or_ge x.1 i with h1 | h1
    · have := hli _ h1
      nlinarith [coeff_mul_pow_nonneg hv hr f x.1, le_gaussNorm hv hr g x.2, coeff_mul_pow_nonneg hv hr g x.2]
    · have h2 : x.2 < j := by
        rcases lt_or_eq_of_le h1 with h1 | h1
        · omega
        · exfalso; apply hne; ext <;> simp <;> omega
      have := hlj _ h2
      nlinarith [coeff_mul_pow_nonneg hv hr g x.2, le_gaussNorm hv hr f x.1, coeff_mul_pow_nonneg hv hr f x.1]
  rw [hi, hj] at key
  rw [hv.mul, hv.mul]
  have e1 : (v (f.coeff x.1) * r ^ x.1) * (v (g.coeff x.2) * r ^ x.2) =
      (v (f.coeff x.1) * v (g.coeff x.2)) * r ^ (i + j) := by rw [← hs, pow_add]; ring
  have e2 : (v (f.coeff i) * r ^ i) * (v (g.coeff j) * r ^ j) =
      (v (f.coeff i) * v (g.coeff j)) * r ^ (i + j) := by rw [pow_add]; ring
  rw [e1, e2] at key
  exact lt_of_mul_lt_mul_right key (pow_nonneg hr _)

theorem gaussNorm_mul (hv : IsMulUltrametricSeminorm v) (hr : 0 ≤ r) (f g : R[X]) :
    gaussNorm v r (f * g) = gaussNorm v r f * gaussNorm v r g :=
  le_antisymm (gaussNorm_mul_le hv hr f g) (le_gaussNorm_mul hv hr f g)

end Desingularization.NonarchimedeanAnalysis.DiscSeminorms
