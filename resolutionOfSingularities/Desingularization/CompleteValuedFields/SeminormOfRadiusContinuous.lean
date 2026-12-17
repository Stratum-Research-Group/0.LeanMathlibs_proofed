import Desingularization.CompleteValuedFields.SeminormOfRadius

namespace Desingularization.NonarchimedeanAnalysis.DiscSeminorms
open Polynomial

theorem hasseDeriv_map_eq_map_hasseDeriv {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R') (i : ℕ)
    (h : R[X]) : hasseDeriv i (h.map φ) = (hasseDeriv i h).map φ := by
  ext n; simp [hasseDeriv_coeff, coeff_map]

section
variable {R S : Type*} [CommRing R] [CommRing S]

theorem C_eval_eq_sum_hasseDeriv_mul_pow (h : R[X]) (c : R) :
    (C (h.eval c) : R[X]) = ∑ i ∈ (taylor (X : R[X]) (h.map C)).support,
      hasseDeriv i h * (C c - X) ^ i := by
  have e := sum_taylor_eq (h.map (C : R →+* R[X])) X
  have e2 := congrArg (eval (C c)) e
  rw [eval_map, eval₂_at_apply] at e2
  rw [← e2, Polynomial.sum, eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [taylor_coeff, hasseDeriv_map_eq_map_hasseDeriv, eval_map, eval₂_C_X]
  simp

variable {ι : R[X] →+* S} {v : S → ℝ} {r : ℝ}

theorem IsMulUltrametricSeminorm.map_pow {T : Type*} [CommRing T] {w : T → ℝ} (hw : IsMulUltrametricSeminorm w) (hw1 : w 1 = 1) (a : T) (n : ℕ) :
    w (a ^ n) = w a ^ n := by
  induction n with
  | zero => simp [hw1]
  | succ n ih => rw [pow_succ, hw.mul, ih, pow_succ]

theorem exists_eval_le_hasseDeriv_mul_pow (hv : IsMulUltrametricSeminorm v) (hv1 : v 1 = 1) (h : R[X]) (c : R) :
    ∃ j, v (ι (C (h.eval c))) ≤ v (ι (hasseDeriv j h)) * v (ι (X - C c)) ^ j := by
  rw [C_eval_eq_sum_hasseDeriv_mul_pow h c, map_sum]
  rcases (taylor (X : R[X]) (h.map C)).support.eq_empty_or_nonempty with he | hne
  · rw [he, Finset.sum_empty, hv.zero]
    exact ⟨0, mul_nonneg (hv.nonneg _) (pow_nonneg (hv.nonneg _) _)⟩
  obtain ⟨j, -, hj⟩ := IsNonarchimedean.finset_image_add_of_nonempty (f := v)
    (fun i => ι (hasseDeriv i h * (C c - X) ^ i)) hv.na hne
  refine ⟨j, hj.trans (le_of_eq ?_)⟩
  rw [map_mul, hv.mul, map_pow, hv.map_pow hv1, ← neg_sub, map_neg, hv.neg]

theorem apply_natCast_le_one (hv : IsMulUltrametricSeminorm v) (hv1 : v 1 = 1) (n : ℕ) : v (n : S) ≤ 1 := by
  induction n with
  | zero => simp [hv.zero]
  | succ n ih => push_cast; exact (hv.na _ _).trans (max_le ih hv1.le)

theorem apply_nsmul_le (hv : IsMulUltrametricSeminorm v) (hv1 : v 1 = 1) (n : ℕ) (z : S) : v (n • z) ≤ v z := by
  rw [nsmul_eq_mul, hv.mul]
  exact mul_le_of_le_one_left (hv.nonneg _) (apply_natCast_le_one hv hv1 n)

theorem IsMulUltrametricSeminorm.comp_C (hv : IsMulUltrametricSeminorm v) : IsMulUltrametricSeminorm (fun b : R => v (ι (C b))) where
  zero := by simp [hv.zero]
  nonneg _ := hv.nonneg _
  mul a b := by simp [hv.mul]
  na a b := by simpa using hv.na _ _
  neg a := by simp [hv.neg]

theorem seminormOfRadius_eq_gaussNorm_taylor (hv : IsMulUltrametricSeminorm v) (hv1 : v 1 = 1) (hr : 0 ≤ r) (c : R) (hc : v (ι (X - C c)) ≤ r)
    (f : R[X]) : seminormOfRadius ι v r f = gaussNorm (fun b => v (ι (C b))) r (taylor c f) := by
  have hw := IsMulUltrametricSeminorm.comp_C (ι := ι) hv
  apply le_antisymm
  · conv_lhs => rw [← sum_taylor_eq f c, Polynomial.sum]
    refine seminormOfRadius_sum_le hv hr _ _ (gaussNorm_nonneg hw hr _) fun i _ => ?_
    rw [seminormOfRadius_mul hv hr, seminormOfRadius_pow hv hv1 hr, seminormOfRadius_C hv hr, seminormOfRadius_X_sub_C hv hv1 hr, max_eq_right hc]
    exact le_gaussNorm hw hr _ i
  · refine gaussNorm_le fun i => ?_
    rw [taylor_coeff]
    obtain ⟨j, hj⟩ := exists_eval_le_hasseDeriv_mul_pow (ι := ι) hv hv1 (hasseDeriv i f) c
    have hcomp : hasseDeriv j (hasseDeriv i f) = (j + i).choose j • hasseDeriv (j + i) f := by
      have := congrArg (fun L => L f) (hasseDeriv_comp (R := R) j i)
      simpa using this
    rw [hcomp, map_nsmul] at hj
    have h1 := hj.trans (mul_le_mul_of_nonneg_right (apply_nsmul_le hv hv1 _ _)
      (pow_nonneg (hv.nonneg _) _))
    calc v (ι (C ((hasseDeriv i f).eval c))) * r ^ i
        ≤ v (ι (hasseDeriv (j + i) f)) * v (ι (X - C c)) ^ j * r ^ i :=
          mul_le_mul_of_nonneg_right h1 (pow_nonneg hr _)
      _ ≤ v (ι (hasseDeriv (j + i) f)) * r ^ j * r ^ i := by
          gcongr
          · exact hv.nonneg _
          · exact hv.nonneg _
      _ = v (ι (hasseDeriv (j + i) f)) * r ^ (j + i) := by rw [pow_add]; ring
      _ ≤ seminormOfRadius ι v r f := hasseDeriv_mul_pow_le_seminormOfRadius hv hr f (j + i)

theorem continuous_seminormOfRadius (f : R[X]) : Continuous fun r : ℝ => seminormOfRadius ι v r f := by
  unfold seminormOfRadius gaussNorm
  exact Continuous.finset_sup'_apply _ fun i _ => continuous_const.mul (continuous_pow i)

end
end Desingularization.NonarchimedeanAnalysis.DiscSeminorms
