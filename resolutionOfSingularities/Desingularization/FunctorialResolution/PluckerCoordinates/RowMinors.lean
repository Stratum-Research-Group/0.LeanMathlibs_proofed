import Mathlib
namespace Desingularization.FunctorialResolution.PluckerCoordinates

open Matrix

variable {D : Type*} [CommRing D] {n dl : ℕ}

def rowMinor (A : Matrix (Fin n) (Fin dl) D) (f : Fin dl → Fin n) : D := (A.submatrix f id).det

abbrev columnSpan (A : Matrix (Fin n) (Fin dl) D) : Submodule D (Fin n → D) :=
  LinearMap.range A.mulVecLin

lemma mem_columnSpan {A : Matrix (Fin n) (Fin dl) D} {x : Fin n → D} :
    x ∈ columnSpan A ↔ ∃ y, A *ᵥ y = x := by
  exact LinearMap.mem_range

lemma updateRow_submatrix_eq_submatrix_update (A : Matrix (Fin n) (Fin dl) D) (f : Fin dl → Fin n) (k : Fin dl)
    (i : Fin n) : (A.submatrix f id).updateRow k (A i) = A.submatrix (Function.update f k i) id := by
  ext j l
  rcases eq_or_ne j k with rfl | hj
  · simp
  · simp [hj]

lemma mul_adjugate_submatrix_eq_rowMinor_update (A : Matrix (Fin n) (Fin dl) D) (f : Fin dl → Fin n) (i : Fin n)
    (k : Fin dl) : (A * adjugate (A.submatrix f id)) i k = rowMinor A (Function.update f k i) := by
  rw [rowMinor, ← updateRow_submatrix_eq_submatrix_update, ← det_transpose]
  have ht : ((A.submatrix f id).updateRow k (A i))ᵀ = (A.submatrix f id)ᵀ.updateCol k (A i) := by
    ext a b
    simp [Matrix.updateRow_apply, Matrix.updateCol_apply]
  rw [ht, ← cramer_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose]
  simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma det_mul_eq_sum_rowMinor (B : Matrix (Fin dl) (Fin n) D) (A : Matrix (Fin n) (Fin dl) D) :
    (B * A).det = ∑ f : Fin dl → Fin n, (∏ k, B k (f k)) * rowMinor A f := by
  calc (B * A).det = Matrix.detRowAlternating (fun k => ∑ j, B k j • A j) := by
        congr 1
        ext k l
        simp [Matrix.mul_apply, Finset.sum_apply]
    _ = ∑ f : Fin dl → Fin n, Matrix.detRowAlternating (fun k => B k (f k) • A (f k)) :=
        (Matrix.detRowAlternating (n := Fin dl) (R := D)).toMultilinearMap.map_sum _
    _ = ∑ f : Fin dl → Fin n, (∏ k, B k (f k)) * rowMinor A f := by
        refine Finset.sum_congr rfl fun f _ => ?_
        show _ = (∏ k, B k (f k)) * (A.submatrix f id).det
        rw [← Matrix.det_mul_column]
        rfl

lemma sum_prod_mul_rowMinor_eq_one {A : Matrix (Fin n) (Fin dl) D} {B : Matrix (Fin dl) (Fin n) D}
    (hB : B * A = 1) : ∑ f : Fin dl → Fin n, (∏ k, B k (f k)) * rowMinor A f = 1 := by
  rw [← det_mul_eq_sum_rowMinor, hB, Matrix.det_one]

lemma rowMinor_smul_mulVec_mem_columnSpan {A A' : Matrix (Fin n) (Fin dl) D} (c : Dˣ) (h : ∀ f, rowMinor A' f = c * rowMinor A f)
    (f : Fin dl → Fin n) (v : Fin dl → D) : rowMinor A f • (A' *ᵥ v) ∈ columnSpan A := by
  have hkey : A' * adjugate (A'.submatrix f id) = (c : D) • (A * adjugate (A.submatrix f id)) := by
    ext i k
    rw [mul_adjugate_submatrix_eq_rowMinor_update, Matrix.smul_apply,
      mul_adjugate_submatrix_eq_rowMinor_update, h, smul_eq_mul]
  have h2 : A * adjugate (A.submatrix f id) = ((c⁻¹ : Dˣ) : D) • (A' * adjugate (A'.submatrix f id)) := by
    rw [hkey, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  have h3 : ((c⁻¹ : Dˣ) : D) * (A'.submatrix f id).det = rowMinor A f := by
    show ((c⁻¹ : Dˣ) : D) * rowMinor A' f = rowMinor A f
    rw [h f, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  rw [mem_columnSpan]
  refine ⟨adjugate (A.submatrix f id) *ᵥ ((A'.submatrix f id) *ᵥ v), ?_⟩
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h2, Matrix.smul_mul, Matrix.mul_assoc, adjugate_mul,
    Matrix.mul_smul, Matrix.mul_one, smul_smul, Matrix.smul_mulVec, h3]

lemma columnSpan_le_of_rowMinor_proportional {A A' : Matrix (Fin n) (Fin dl) D} (hA : ∃ B : Matrix (Fin dl) (Fin n) D, B * A = 1) (c : Dˣ)
    (h : ∀ f, rowMinor A' f = c * rowMinor A f) : columnSpan A' ≤ columnSpan A := by
  obtain ⟨B, hB⟩ := hA
  intro x hx
  obtain ⟨v, rfl⟩ := mem_columnSpan.mp hx
  have hsum := sum_prod_mul_rowMinor_eq_one hB
  have hv : A' *ᵥ v = ∑ f : Fin dl → Fin n, (∏ k, B k (f k)) • (rowMinor A f • (A' *ᵥ v)) := by
    simp_rw [smul_smul, ← Finset.sum_smul, hsum, one_smul]
  rw [hv]
  exact Submodule.sum_mem _ fun f _ => Submodule.smul_mem _ _ (rowMinor_smul_mulVec_mem_columnSpan c h f v)

theorem columnSpan_eq_of_rowMinor_proportional {A A' : Matrix (Fin n) (Fin dl) D} (hA : ∃ B : Matrix (Fin dl) (Fin n) D, B * A = 1)
    (hA' : ∃ B : Matrix (Fin dl) (Fin n) D, B * A' = 1) (c : Dˣ) (h : ∀ f, rowMinor A' f = c * rowMinor A f) :
    columnSpan A = columnSpan A' := by
  refine le_antisymm ?_ (columnSpan_le_of_rowMinor_proportional hA c h)
  refine columnSpan_le_of_rowMinor_proportional hA' c⁻¹ fun f => ?_
  rw [h f, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

private lemma mul_leftInverse_mul_eq_of_columnSpan_le {A A' : Matrix (Fin n) (Fin dl) D}
    {B : Matrix (Fin dl) (Fin n) D} (hB : B * A = 1) (hle : columnSpan A' ≤ columnSpan A) :
    A * (B * A') = A' := by
  have key : ∀ v, A *ᵥ (B *ᵥ (A' *ᵥ v)) = A' *ᵥ v := by
    intro v
    obtain ⟨y, hy⟩ := mem_columnSpan.mp (hle (mem_columnSpan.mpr ⟨v, rfl⟩))
    have hy' : B *ᵥ (A *ᵥ y) = y := by
      rw [Matrix.mulVec_mulVec, hB, Matrix.one_mulVec]
    rw [← hy, hy']
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun v => ?_
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact key v

private lemma rowMinor_mul_right (A : Matrix (Fin n) (Fin dl) D) (P : Matrix (Fin dl) (Fin dl) D)
    (f : Fin dl → Fin n) : rowMinor (A * P) f = rowMinor A f * P.det := by
  simp only [rowMinor]
  rw [← Matrix.det_mul]
  rfl

theorem rowMinor_proportional_of_columnSpan_eq {A A' : Matrix (Fin n) (Fin dl) D} (hA : ∃ B : Matrix (Fin dl) (Fin n) D, B * A = 1)
    (hA' : ∃ B : Matrix (Fin dl) (Fin n) D, B * A' = 1) (h : columnSpan A = columnSpan A') :
    ∃ c : Dˣ, ∀ f, rowMinor A' f = c * rowMinor A f := by
  obtain ⟨B, hB⟩ := hA
  obtain ⟨B', hB'⟩ := hA'
  have hP : A * (B * A') = A' := mul_leftInverse_mul_eq_of_columnSpan_le hB h.ge
  have hQ : A' * (B' * A) = A := mul_leftInverse_mul_eq_of_columnSpan_le hB' h.le
  have hPQ : (B * A') * (B' * A) = 1 := by
    rw [Matrix.mul_assoc, hQ, hB]
  have hdet : (B * A').det * (B' * A).det = 1 := by
    rw [← Matrix.det_mul, hPQ, Matrix.det_one]
  refine ⟨(IsUnit.of_mul_eq_one _ hdet).unit, fun f => ?_⟩
  rw [IsUnit.unit_spec]
  conv_lhs => rw [← hP]
  rw [rowMinor_mul_right, mul_comm]

lemma rowMinor_eq_zero_or_unit_mul_sorted (f : Fin dl → Fin n) :
    (∀ M : Matrix (Fin n) (Fin dl) D, rowMinor M f = 0) ∨
    ∃ s : Fin dl ↪o Fin n, ∃ u : D, ∀ M : Matrix (Fin n) (Fin dl) D, rowMinor M f = u * rowMinor M s := by
  by_cases hf : Function.Injective f
  · right
    have hmono : StrictMono (f ∘ Tuple.sort f) :=
      (Tuple.monotone_sort f).strictMono_of_injective (hf.comp (Tuple.sort f).injective)
    refine ⟨OrderEmbedding.ofStrictMono _ hmono,
      ((Equiv.Perm.sign (Tuple.sort f)⁻¹ : ℤ) : D), fun M => ?_⟩
    simp only [rowMinor]
    rw [← Matrix.det_permute]
    congr 1
    ext i j
    simp
  · left
    intro M
    simp only [Function.Injective, not_forall] at hf
    obtain ⟨i, j, hij, hne⟩ := hf
    exact Matrix.det_zero_of_row_eq hne (by funext k; simp [hij])

lemma rowMinor_proportional_of_sorted {A A' : Matrix (Fin n) (Fin dl) D} (c : D)
    (h : ∀ s : Fin dl ↪o Fin n, rowMinor A' s = c * rowMinor A s) (f : Fin dl → Fin n) :
    rowMinor A' f = c * rowMinor A f := by
  rcases rowMinor_eq_zero_or_unit_mul_sorted (D := D) f with h0 | ⟨s, u, hu⟩
  · rw [h0, h0, mul_zero]
  · rw [hu, hu, h s]
    ring

theorem exists_unit_rowMinor_eq_of_range_eq {A A' : Matrix (Fin n) (Fin dl) D} (hA : ∃ B : Matrix (Fin dl) (Fin n) D, B * A = 1)
    (hA' : ∃ B : Matrix (Fin dl) (Fin n) D, B * A' = 1) (h : LinearMap.range A.mulVecLin = LinearMap.range A'.mulVecLin) :
    ∃ c : Dˣ, ∀ s : Fin dl ↪o Fin n, rowMinor A' s = c * rowMinor A s := by
  obtain ⟨c, hc⟩ := rowMinor_proportional_of_columnSpan_eq hA hA' h
  exact ⟨c, fun s => hc s⟩

theorem range_eq_of_sorted_rowMinor_proportional {A A' : Matrix (Fin n) (Fin dl) D} (hA : ∃ B : Matrix (Fin dl) (Fin n) D, B * A = 1)
    (hA' : ∃ B : Matrix (Fin dl) (Fin n) D, B * A' = 1) (h : ∃ c : Dˣ, ∀ s : Fin dl ↪o Fin n, rowMinor A' s = c * rowMinor A s) :
    LinearMap.range A.mulVecLin = LinearMap.range A'.mulVecLin := by
  obtain ⟨c, hc⟩ := h
  exact columnSpan_eq_of_rowMinor_proportional hA hA' c
    (fun f => rowMinor_proportional_of_sorted (c : D) hc f)

theorem columnSpan_eq_of_rowMinor_relation {A A' : Matrix (Fin n) (Fin dl) D} (hA : ∃ B : Matrix (Fin dl) (Fin n) D, B * A = 1)
    (hA' : ∃ B : Matrix (Fin dl) (Fin n) D, B * A' = 1)
    (h : ∃ l l' : Dˣ, ∀ s : Fin dl ↪o Fin n, (l : D) * rowMinor A s = l' * rowMinor A' s) :
    LinearMap.range A.mulVecLin = LinearMap.range A'.mulVecLin := by
  obtain ⟨l, l', hl⟩ := h
  refine range_eq_of_sorted_rowMinor_proportional hA hA' ⟨l'⁻¹ * l, fun s => ?_⟩
  rw [Units.val_mul, mul_assoc, hl s, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

end Desingularization.FunctorialResolution.PluckerCoordinates
