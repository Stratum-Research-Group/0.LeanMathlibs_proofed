import Desingularization.LogResolution.SphericallyCompleteFields.RowCombination
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.EmbeddingPairRows

section
variable {N : Type u} [NormedField N] [IsUltrametricDist N] {m : ℕ}

lemma isLowerTriangular_map {Ω : Type u} [Field Ω] (ι : N →+* Ω) {X : Matrix (Fin m) (Fin m) N} (h : IsLowerTriangular X) :
    IsLowerTriangular (X.map ι) := fun a l hal => by rw [Matrix.map_apply, h a l hal, map_zero]

lemma forallIsometricEmbeddingPairs_norm_sub_row_coord_le (K : Subfield N) (M B : Matrix (Fin m) (Fin m) N) (hMl : IsLowerTriangular M)
    (hMd : ∀ a, M a a ∈ K ∧ M a a ≠ 0) (hBl : IsLowerTriangular B) (hBK : ∀ a l, B a l ∈ K)
    (hdB : ∀ a, B a a = M a a)
    (hW : ForallIsometricEmbeddingPairs K (fun _ _ ι₁ ι₂ => IsFrameDistLE (M.map ι₁) (M.map ι₂) 1)) (T : Fin m) {σ : ℝ}
    (hσ : 0 ≤ σ) (hG : ∀ k, k < T → ∀ l, ‖(M * B⁻¹) k l‖ ≤ σ) (l : Fin m) :
    ForallIsometricEmbeddingPairs K (fun _ _ ι₁ ι₂ => ‖ι₁ ((M * B⁻¹) T l) - ι₂ ((M * B⁻¹) T l)‖ ≤ σ) := by
  intro Ω _ _ ι₁ ι₂ hι hK
  have hcM : ∀ a, M a a ≠ 0 := fun a => (hMd a).2
  have hcB : ∀ a, B a a ≠ 0 := fun a => by rw [hdB]; exact hcM a
  have hBu := hBl.isUnit_det hcB
  have hBB : B.map ι₁ = B.map ι₂ := by
    ext a l; rw [Matrix.map_apply, Matrix.map_apply, hK _ (hBK a l)]
  have e : ∀ ι : N →+* Ω, ι ((M * B⁻¹) T l) = (M.map ι * (B.map ι)⁻¹) T l := by
    intro ι
    rw [inv_map_eq_map_inv ι B hBu, ← Matrix.map_mul, Matrix.map_apply]
  rw [e ι₁, e ι₂, hBB]
  have h := norm_mul_inv_row_sub_le_mul (P₁ := M.map ι₁) (P₂ := M.map ι₂) (Q := B.map ι₂) (isLowerTriangular_map ι₁ hMl)
    (isLowerTriangular_map ι₂ hMl) (fun a => by rw [Matrix.map_apply]; exact (map_ne_zero ι₂).2 (hcM a))
    (fun a => by rw [Matrix.map_apply, Matrix.map_apply, hK _ (hMd a).1]) T zero_le_one hσ
    (fun k _ => ((hW Ω ι₁ ι₂ hι hK) T k).1)
    (fun k hk l' => by
      rw [inv_map_eq_map_inv ι₂ B hBu, ← Matrix.map_mul, Matrix.map_apply, (hι _).2]
      exact hG k hk l') l
  rwa [one_mul] at h

lemma mul_apply_mem_of_forall_mem (K : Subfield N) {X Y : Matrix (Fin m) (Fin m) N} (hX : ∀ a l, X a l ∈ K)
    (hY : ∀ a l, Y a l ∈ K) (a l : Fin m) : (X * Y) a l ∈ K := by
  rw [Matrix.mul_apply]
  exact Subfield.sum_mem _ fun k _ => Subfield.mul_mem _ (hX a k) (hY k l)

variable {p : ℕ}

lemma exists_norm_rows_le_succ_of_approxOfEmbeddingPairInvariant (hPairInvariance : ApproxOfEmbeddingPairInvariant.{u} p) [CharP N p] (K : Subfield N) (n : ℕ) (z : Fin n → K)
    (hz : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z) (hz' : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun s => (z s : N))) (M : Matrix (Fin m) (Fin m) N)
    (hMl : IsLowerTriangular M) (hMd : ∀ a, M a a ∈ K ∧ M a a ≠ 0)
    (hW : ForallIsometricEmbeddingPairs K (fun _ _ ι₁ ι₂ => IsFrameDistLE (M.map ι₁) (M.map ι₂) 1)) {δ : ℝ} (hδ : 1 < δ)
    (B : Matrix (Fin m) (Fin m) N) (hBl : IsLowerTriangular B) (hBK : ∀ a l, B a l ∈ K)
    (hdB : ∀ a, B a a = M a a) (k : ℕ) (T : Fin m)
    (hG : ∀ a : Fin m, a < T → ∀ l, ‖(M * B⁻¹) a l‖ ≤ δ ^ k ∧ ‖(B * M⁻¹) a l‖ ≤ δ ^ k) :
    ∃ B' : Matrix (Fin m) (Fin m) N, IsLowerTriangular B' ∧ (∀ a l, B' a l ∈ K) ∧ (∀ a, B' a a = M a a) ∧
      ∀ a : Fin m, a ≤ T → ∀ l,
        ‖(M * B'⁻¹) a l‖ ≤ δ ^ (2 * k + 1) ∧ ‖(B' * M⁻¹) a l‖ ≤ δ ^ (2 * k + 1) := by
  have hδ0 : 0 ≤ δ := le_trans zero_le_one hδ.le
  have hex : ∀ l : Fin m, ∃ y ∈ K, ‖(M * B⁻¹) T l - y‖ ≤ δ ^ (k + 1) := fun l =>
    hPairInvariance N K n z hz hz' _ (δ ^ k) (δ ^ (k + 1)) (pow_nonneg hδ0 _)
      (pow_lt_pow_right₀ hδ (Nat.lt_succ_self k))
      (forallIsometricEmbeddingPairs_norm_sub_row_coord_le K M B hMl hMd hBl hBK hdB hW T (pow_nonneg hδ0 _) (fun a ha l => (hG a ha l).1) l)
  choose y hyK hy using hex
  set y' : Fin m → N := fun l => if l < T then y l else 0 with hy'
  have hcB : ∀ a, B a a ≠ 0 := fun a => by rw [hdB]; exact (hMd a).2
  obtain ⟨hl, hdiag, hbd⟩ := addRowCombination_isLowerTriangular_and_norm_le (A := M) (B := B) hMl hBl hcB (fun a => (hdB a).symm) T y'
    (fun l hl => by simp [hy', not_lt.2 hl]) (one_le_pow₀ hδ.le) (one_le_pow₀ hδ.le) hG
    (fun l hl => by simp only [hy', if_pos hl]; exact hy l)
  refine ⟨addRowCombination T y' B, hl, ?_, fun a => by rw [hdiag, hdB], ?_⟩
  · refine mul_apply_mem_of_forall_mem K (fun a l => ?_) hBK
    rw [Matrix.add_apply, Matrix.one_apply, Matrix.of_apply]
    refine Subfield.add_mem _ ?_ ?_
    · split_ifs <;> simp [Subfield.one_mem, Subfield.zero_mem]
    · simp only [hy']; split_ifs <;> simp [hyK, Subfield.zero_mem]
  · intro a ha l
    have := hbd a ha l
    rwa [← pow_add, show k + 1 + k = 2 * k + 1 by ring] at this

lemma exists_norm_rows_le_of_approxOfEmbeddingPairInvariant (hPairInvariance : ApproxOfEmbeddingPairInvariant.{u} p) [CharP N p] (K : Subfield N) (n : ℕ) (z : Fin n → K)
    (hz : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p z) (hz' : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun s => (z s : N))) (M : Matrix (Fin m) (Fin m) N)
    (hMl : IsLowerTriangular M) (hMd : ∀ a, M a a ∈ K ∧ M a a ≠ 0)
    (hW : ForallIsometricEmbeddingPairs K (fun _ _ ι₁ ι₂ => IsFrameDistLE (M.map ι₁) (M.map ι₂) 1)) {δ : ℝ} (hδ : 1 < δ) :
    ∀ t, t ≤ m → ∃ (B : Matrix (Fin m) (Fin m) N) (k : ℕ), IsLowerTriangular B ∧ (∀ a l, B a l ∈ K) ∧
      (∀ a, B a a = M a a) ∧ k < 2 ^ t ∧
      ∀ a : Fin m, (a : ℕ) < t → ∀ l, ‖(M * B⁻¹) a l‖ ≤ δ ^ k ∧ ‖(B * M⁻¹) a l‖ ≤ δ ^ k
  | 0, _ => by
    refine ⟨Matrix.diagonal fun a => M a a, 0, fun a l h => Matrix.diagonal_apply_ne _ (ne_of_lt h),
      fun a l => ?_, fun a => Matrix.diagonal_apply_eq _ a, by norm_num,
      fun _ ha => absurd ha (Nat.not_lt_zero _)⟩
    by_cases h : a = l
    · subst h; rw [Matrix.diagonal_apply_eq]; exact (hMd a).1
    · rw [Matrix.diagonal_apply_ne _ h]; exact K.zero_mem
  | t + 1, ht => by
    obtain ⟨B, k, hBl, hBK, hdB, hk, hG⟩ := exists_norm_rows_le_of_approxOfEmbeddingPairInvariant hPairInvariance K n z hz hz' M hMl hMd hW hδ t (by omega)
    obtain ⟨B', h1, h2, h3, h4⟩ := exists_norm_rows_le_succ_of_approxOfEmbeddingPairInvariant hPairInvariance K n z hz hz' M hMl hMd hW hδ B hBl hBK hdB k
      ⟨t, by omega⟩ (fun a ha l => hG a ha l)
    refine ⟨B', 2 * k + 1, h1, h2, h3, by rw [pow_succ]; omega,
      fun a ha l => h4 a (Nat.lt_succ_iff.1 ha) l⟩

end

theorem frameApproxOfEmbeddingInvariant_of_pairInvariant {p : ℕ} (hPairInvariance : ApproxOfEmbeddingPairInvariant.{u} p) : FrameApproxOfEmbeddingInvariant.{u} p := by
  intro N _ _ _ K n m z M hz hz' hMd hMl hW ρ hρ
  set δ := ρ ^ (((2 ^ m : ℕ) : ℝ)⁻¹)
  have hδ : 1 < δ := Real.one_lt_rpow hρ (inv_pos.2 (by positivity))
  obtain ⟨B, k, hBl, hBK, hdB, hk, hG⟩ := exists_norm_rows_le_of_approxOfEmbeddingPairInvariant hPairInvariance K n z hz hz' M hMl hMd hW hδ m le_rfl
  refine ⟨B, ⟨hdB, hBl, hBK⟩, fun a l => ?_⟩
  have hle : δ ^ k ≤ ρ := by
    calc δ ^ k ≤ δ ^ (2 ^ m) := pow_le_pow_right₀ hδ.le hk.le
      _ = ρ := Real.rpow_inv_natCast_pow (by linarith) (by positivity)
  exact ⟨(hG a a.2 l).2.trans hle, (hG a a.2 l).1.trans hle⟩

end Desingularization.LogResolution.AdditivePolynomials.EmbeddingPairRows
