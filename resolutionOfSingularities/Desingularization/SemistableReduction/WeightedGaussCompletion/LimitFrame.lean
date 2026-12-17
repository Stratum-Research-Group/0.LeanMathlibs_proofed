import Desingularization.SemistableReduction.WeightedGaussCompletion.LowerTriangularMatrix
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.TriangularFrameApproximation

section
variable {M : Type u} [NormedField M] [IsUltrametricDist M] {m : ℕ}

def RowsApproximate (A : ℕ → Matrix (Fin m) (Fin m) M) (B : Matrix (Fin m) (Fin m) M) (t : ℕ) (σ : ℕ → ℝ) :
    Prop :=
  ∀ n (a : Fin m), (a : ℕ) < t → ∀ l, ‖(A n * B⁻¹) a l‖ ≤ σ n ∧ ‖(B * (A n)⁻¹) a l‖ ≤ σ n

variable {c : Fin m → M} {A : ℕ → Matrix (Fin m) (Fin m) M} {ρ : ℕ → ℝ}

lemma isLowerTriangular_of_isLowerTriangularWithDiagIn {X : Matrix (Fin m) (Fin m) M} (h : IsLowerTriangularWithDiagIn ⊤ c X) : IsLowerTriangular X := h.2.1

lemma norm_mul_inv_apply_sub_le (hc : ∀ a, c a ≠ 0) (hA : ∀ n, IsLowerTriangularWithDiagIn ⊤ c (A n)) (h1 : ∀ n, 1 ≤ ρ n)
    (hW : ∀ n n', n ≤ n' → MatrixDistLe (A n) (A n') (ρ n)) (B : Matrix (Fin m) (Fin m) M) (K : ℕ)
    (T : Fin m) (hG : RowsApproximate A B T (fun n => ρ n ^ K)) (n n' : ℕ) (hn : n ≤ n') (l : Fin m) :
    ‖(A n' * B⁻¹) T l - (A n * B⁻¹) T l‖ ≤ ρ n ^ (K + 1) := by
  have hAn : IsLowerTriangular (A n) := isLowerTriangular_of_isLowerTriangularWithDiagIn (hA n)
  have hAn' : IsLowerTriangular (A n') := isLowerTriangular_of_isLowerTriangularWithDiagIn (hA n')
  have hdn : ∀ a, A n a a ≠ 0 := fun a => by rw [(hA n).1 a]; exact hc a
  have e : A n' * B⁻¹ = (A n' * (A n)⁻¹) * (A n * B⁻¹) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (A n)⁻¹, Matrix.nonsing_inv_mul _ (hAn.isUnit_det hdn),
      Matrix.one_mul]
  have e2 : (A n' * B⁻¹) T l - (A n * B⁻¹) T l =
      ((A n' * (A n)⁻¹ - 1) * (A n * B⁻¹)) T l := by
    rw [Matrix.sub_mul, Matrix.one_mul, ← e, Matrix.sub_apply]
  rw [e2]
  have hGd : (A n' * (A n)⁻¹) T T = 1 :=
    hAn'.mul_inv_apply_diag_eq_one hAn hdn (fun a => by rw [(hA n).1 a, (hA n').1 a]) T
  have hGl : IsLowerTriangular (A n' * (A n)⁻¹) := hAn'.mul (hAn.inv hdn)
  have hpos : 0 ≤ ρ n := le_trans zero_le_one (h1 n)
  refine norm_mul_apply_le T l (pow_nonneg hpos _) fun k => ?_
  rcases lt_trichotomy k T with hk | hk | hk
  · rw [Matrix.sub_apply, Matrix.one_apply_ne (ne_of_gt hk), sub_zero, norm_mul, pow_succ']
    exact mul_le_mul ((hW n n' hn) T k).2 (hG n k hk l).1 (norm_nonneg _) hpos
  · subst hk; rw [Matrix.sub_apply, hGd, Matrix.one_apply_eq, sub_self, zero_mul, norm_zero]
    exact pow_nonneg hpos _
  · rw [Matrix.sub_apply, hGl T k hk, Matrix.one_apply_ne (ne_of_lt hk), sub_zero, zero_mul,
      norm_zero]
    exact pow_nonneg hpos _

lemma exists_near_all_mul_inv_apply (hsph : Desingularization.AbsorbingWords.SphericallyComplete M) (hc : ∀ a, c a ≠ 0)
    (hA : ∀ n, IsLowerTriangularWithDiagIn ⊤ c (A n)) (h1 : ∀ n, 1 ≤ ρ n)
    (hW : ∀ n n', n ≤ n' → MatrixDistLe (A n) (A n') (ρ n)) (B : Matrix (Fin m) (Fin m) M) (K : ℕ)
    (T : Fin m) (hG : RowsApproximate A B T (fun n => ρ n ^ K)) (l : Fin m) :
    ∃ z : M, ∀ n, ‖z - (A n * B⁻¹) T l‖ ≤ ρ n ^ (K + 1) := by
  set w : ℕ → M := fun n => (A n * B⁻¹) T l
  have hd : ∀ n n', n ≤ n' → dist (w n') (w n) ≤ ρ n ^ (K + 1) := fun n n' hn => by
    rw [dist_eq_norm]; exact norm_mul_inv_apply_sub_le hc hA h1 hW B K T hG n n' hn l
  have hr : ∀ n, 0 ≤ ρ n ^ (K + 1) := fun n => pow_nonneg (le_trans zero_le_one (h1 n)) _
  obtain ⟨z, hz⟩ := hsph (Set.range fun n => (w n, ρ n ^ (K + 1))) (Set.range_nonempty _) (by
    rintro _ ⟨n, rfl⟩ _ ⟨n', rfl⟩
    rcases le_total n n' with h | h
    · refine ⟨w n', ?_, ?_⟩
      · exact Metric.mem_closedBall.2 (hd n n' h)
      · exact Metric.mem_closedBall.2 (by rw [dist_self]; exact hr n')
    · refine ⟨w n, ?_, ?_⟩
      · exact Metric.mem_closedBall.2 (by rw [dist_self]; exact hr n)
      · exact Metric.mem_closedBall.2 (hd n' n h))
  refine ⟨z, fun n => ?_⟩
  have := Set.mem_iInter₂.1 hz _ ⟨n, rfl⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at this
  exact this

lemma exists_frame_rowsApproximate_succ (hsph : Desingularization.AbsorbingWords.SphericallyComplete M) (hc : ∀ a, c a ≠ 0)
    (hA : ∀ n, IsLowerTriangularWithDiagIn ⊤ c (A n)) (h1 : ∀ n, 1 ≤ ρ n)
    (hW : ∀ n n', n ≤ n' → MatrixDistLe (A n) (A n') (ρ n)) (B : Matrix (Fin m) (Fin m) M)
    (hB : IsLowerTriangularWithDiagIn ⊤ c B) (K : ℕ) (T : Fin m) (hG : RowsApproximate A B T (fun n => ρ n ^ K)) :
    ∃ B', IsLowerTriangularWithDiagIn ⊤ c B' ∧ RowsApproximate A B' (T + 1) (fun n => ρ n ^ (2 * K + 1)) := by
  choose z hz using fun l => exists_near_all_mul_inv_apply hsph hc hA h1 hW B K T hG l
  set y : Fin m → M := fun l => if l < T then z l else 0 with hy
  set N : Matrix (Fin m) (Fin m) M := Matrix.of fun a l => if a = T then y l else 0 with hN
  have hyT : y T = 0 := by simp [hy]
  have hNN : N * N = 0 := by
    ext a l
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [hN, Matrix.of_apply]
    by_cases ha : a = T <;> by_cases hk : k = T <;> simp [ha, hk, hyT]
  have hEinv : (1 + N)⁻¹ = 1 - N := Matrix.inv_eq_right_inv (by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hNN, sub_zero,
      sub_add_cancel])
  have hEl : IsLowerTriangular (1 + N) := by
    intro a l hal
    rw [Matrix.add_apply, Matrix.one_apply_ne (ne_of_lt hal)]
    simp only [hN, Matrix.of_apply, hy]
    by_cases ha : a = T
    · rw [ha] at hal; simp [ha, not_lt.2 hal.le]
    · simp [ha]
  have hEd : ∀ a, (1 + N) a a = 1 := by
    intro a
    rw [Matrix.add_apply, Matrix.one_apply_eq]
    simp only [hN, Matrix.of_apply, hy]
    by_cases ha : a = T
    · simp [ha]
    · simp [ha]
  have hBl : IsLowerTriangular B := isLowerTriangular_of_isLowerTriangularWithDiagIn hB
  have hcB : ∀ a, B a a ≠ 0 := fun a => by rw [hB.1 a]; exact hc a
  set B' := (1 + N) * B with hB'
  have hB'l : IsLowerTriangular B' := hEl.mul hBl
  have hB'd : ∀ a, B' a a = c a := fun a => by rw [hB', hEl.mul_apply_diag hBl, hEd, one_mul, hB.1]
  have hcB' : ∀ a, B' a a ≠ 0 := fun a => by rw [hB'd]; exact hc a
  refine ⟨B', ⟨hB'd, hB'l, fun _ _ => Subfield.mem_top _⟩, ?_⟩
  intro n a ha l
  have hAn : IsLowerTriangular (A n) := isLowerTriangular_of_isLowerTriangularWithDiagIn (hA n)
  have hdn : ∀ a, A n a a ≠ 0 := fun a => by rw [(hA n).1 a]; exact hc a
  have hpos : 0 ≤ ρ n := le_trans zero_le_one (h1 n)
  have hK : ρ n ^ K ≤ ρ n ^ (2 * K + 1) := pow_le_pow_right₀ (h1 n) (by omega)
  have hK1 : ρ n ^ (K + 1) ≤ ρ n ^ (2 * K + 1) := pow_le_pow_right₀ (h1 n) (by omega)
  have h1K : 1 ≤ ρ n ^ (2 * K + 1) := one_le_pow₀ (h1 n)
  set X := A n * B⁻¹ with hX
  set Y := B * (A n)⁻¹ with hY
  have hXl : IsLowerTriangular X := hAn.mul (hBl.inv hcB)
  have hXd : X T T = 1 := hAn.mul_inv_apply_diag_eq_one hBl hcB (fun a => by rw [(hA n).1, hB.1]) T
  have eU : A n * B'⁻¹ = X - X * N := by
    rw [hB', Matrix.mul_inv_rev, hEinv, hX, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_sub,
      Matrix.mul_assoc]
  have eV : B' * (A n)⁻¹ = (1 + N) * Y := by rw [hB', hY, Matrix.mul_assoc]
  have hXN : ∀ a l, (X * N) a l = X a T * y l := by
    intro a l
    rw [Matrix.mul_apply, Finset.sum_eq_single T (fun k _ hk => by simp [hN, hk])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp [hN]
  have hNY : ∀ a l, a ≠ T → ((1 + N) * Y) a l = Y a l := by
    intro a l ha
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply]
    simp [hN, ha]
  have hUlow : ∀ a : Fin m, a < T → ∀ l, (A n * B'⁻¹) a l = X a l := by
    intro a ha l
    rw [eU, Matrix.sub_apply, hXN, hXl a T ha, zero_mul, sub_zero]
  have hVlow : ∀ a : Fin m, a < T → ∀ l, (B' * (A n)⁻¹) a l = Y a l := by
    intro a ha l
    rw [eV, hNY a l (ne_of_lt ha)]
  have hUT : ∀ l, l < T → ‖(A n * B'⁻¹) T l‖ ≤ ρ n ^ (K + 1) := by
    intro l hl
    rw [eU, Matrix.sub_apply, hXN, hXd, one_mul]
    have : y l = z l := by simp [hy, hl]
    rw [this, ← norm_neg, neg_sub]
    exact hz l n
  have hUT' : ∀ l, ‖(A n * B'⁻¹) T l‖ ≤ ρ n ^ (2 * K + 1) := by
    intro l
    rcases lt_trichotomy l T with hl | hl | hl
    · exact (hUT l hl).trans hK1
    · subst hl
      rw [hAn.mul_inv_apply_diag_eq_one hB'l hcB' (fun a => by rw [(hA n).1, hB'd]) l, norm_one]
      exact h1K
    · rw [(hAn.mul (hB'l.inv hcB')) T l hl, norm_zero]
      exact le_trans zero_le_one h1K
  rcases Nat.lt_succ_iff_lt_or_eq.1 ha with ha | ha
  · have ha' : a < T := ha
    rw [hUlow a ha' l, hVlow a ha' l]
    exact ⟨(hG n a ha l).1.trans hK, (hG n a ha l).2.trans hK⟩
  · have ha' : a = T := Fin.ext ha
    subst ha'
    refine ⟨hUT' l, ?_⟩
    have hU1 : (A n * B'⁻¹) * (B' * (A n)⁻¹) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc B'⁻¹, Matrix.nonsing_inv_mul _ (hB'l.isUnit_det hcB'),
        Matrix.one_mul, Matrix.mul_nonsing_inv _ (hAn.isUnit_det hdn)]
    have eV2 : B' * (A n)⁻¹ = 1 - (A n * B'⁻¹ - 1) * (B' * (A n)⁻¹) := by
      rw [Matrix.sub_mul, hU1, Matrix.one_mul, sub_sub_cancel]
    rw [eV2, Matrix.sub_apply]
    refine (norm_sub_le_max _ _).trans (max_le ?_ ?_)
    · rw [Matrix.one_apply]; split_ifs
      · rw [norm_one]; exact h1K
      · rw [norm_zero]; exact le_trans zero_le_one h1K
    · refine norm_mul_apply_le a l (le_trans zero_le_one h1K) fun k => ?_
      rcases lt_trichotomy k a with hk | hk | hk
      · rw [Matrix.sub_apply, Matrix.one_apply_ne (ne_of_gt hk), sub_zero, norm_mul,
          hVlow k hk l]
        beta_reduce
        rw [show 2 * K + 1 = (K + 1) + K by ring, pow_add]
        exact mul_le_mul (hUT k hk) (hG n k hk l).2 (norm_nonneg _) (pow_nonneg hpos _)
      · rw [hk]
        rw [Matrix.sub_apply, hAn.mul_inv_apply_diag_eq_one hB'l hcB' (fun b => by rw [(hA n).1, hB'd]) a,
          Matrix.one_apply_eq, sub_self, zero_mul, norm_zero]
        exact le_trans zero_le_one h1K
      · rw [Matrix.sub_apply, (hAn.mul (hB'l.inv hcB')) a k hk, Matrix.one_apply_ne (ne_of_lt hk),
          sub_zero, zero_mul, norm_zero]
        exact le_trans zero_le_one h1K

lemma exists_frame_rowsApproximate (hsph : Desingularization.AbsorbingWords.SphericallyComplete M) (hc : ∀ a, c a ≠ 0)
    (hA : ∀ n, IsLowerTriangularWithDiagIn ⊤ c (A n)) (h1 : ∀ n, 1 ≤ ρ n)
    (hW : ∀ n n', n ≤ n' → MatrixDistLe (A n) (A n') (ρ n)) :
    ∀ t, t ≤ m → ∃ (B : Matrix (Fin m) (Fin m) M) (K : ℕ), IsLowerTriangularWithDiagIn ⊤ c B ∧
      RowsApproximate A B t (fun n => ρ n ^ K)
  | 0, _ => ⟨Matrix.diagonal c, 0, ⟨fun a => Matrix.diagonal_apply_eq c a,
      fun _ _ h => Matrix.diagonal_apply_ne c (ne_of_lt h), fun _ _ => Subfield.mem_top _⟩,
      fun _ _ ha => absurd ha (Nat.not_lt_zero _)⟩
  | t + 1, ht => by
    obtain ⟨B, K, hB, hG⟩ := exists_frame_rowsApproximate hsph hc hA h1 hW t (by omega)
    obtain ⟨B', hB', hG'⟩ := exists_frame_rowsApproximate_succ hsph hc hA h1 hW B hB K ⟨t, by omega⟩ hG
    exact ⟨B', 2 * K + 1, hB', hG'⟩

end

theorem existsLimitFrameOfSphComplete : ExistsLimitFrameOfSphComplete.{u} := by
  intro M _ _ m c A ρ hsph hc hA hanti h1 hlim hW
  obtain ⟨B, K, hB, hG⟩ := exists_frame_rowsApproximate hsph hc hA h1 hW m le_rfl
  refine ⟨B, hB, fun r hr => ?_⟩
  have hW' : ∀ n, MatrixDistLe (A n) B (ρ n ^ K) := fun n a l => hG n a a.2 l
  rcases Nat.eq_zero_or_pos K with hK | hK
  · exact ⟨0, fun n _ => matrixDistLe_mono (hW' n) (by rw [hK, pow_zero]; exact hr.le)⟩
  · set s := r ^ ((K : ℝ)⁻¹)
    have hs : 1 < s := Real.one_lt_rpow hr (inv_pos.2 (by exact_mod_cast hK))
    obtain ⟨n₀, hn₀⟩ := hlim s hs
    refine ⟨n₀, fun n hn => matrixDistLe_mono (hW' n) ?_⟩
    calc ρ n ^ K ≤ s ^ K :=
          pow_le_pow_left₀ (le_trans zero_le_one (h1 n)) ((hanti hn).trans hn₀) K
      _ = r := Real.rpow_inv_natCast_pow (by linarith) (by omega)

end Desingularization.SemistableReduction.AdditivePolynomials.TriangularFrameApproximation
