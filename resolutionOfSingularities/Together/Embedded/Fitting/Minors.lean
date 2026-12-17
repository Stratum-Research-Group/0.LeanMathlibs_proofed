import Mathlib

namespace Together.Embedded

open Matrix

variable {R S : Type*} [CommRing R] [CommRing S] {m n p : Type*}

def minorsIdeal (A : Matrix m n R) (k : ℕ) : Ideal R :=
  Ideal.span {x | ∃ (r : Fin k → m) (c : Fin k → n), (A.submatrix r c).det = x}

theorem det_submatrix_mem_minorsIdeal (A : Matrix m n R) {k : ℕ} (r : Fin k → m) (c : Fin k → n) :
    (A.submatrix r c).det ∈ minorsIdeal A k :=
  Ideal.subset_span ⟨r, c, rfl⟩

theorem minorsIdeal_det_mul_eq_sum {k : ℕ} [Fintype n] [DecidableEq n]
    (P : Matrix (Fin k) n R) (Q : Matrix n (Fin k) R) :
    (P * Q).det = ∑ f : Fin k → n, (∏ i, Q (f i) i) * (P.submatrix id f).det := by
  rw [← det_transpose, transpose_mul]
  have h : (Qᵀ * Pᵀ) = fun i => ∑ l, Q l i • Pᵀ l := by
    ext i j
    simp [Matrix.mul_apply, Finset.sum_apply, mul_comm]
  show detRowAlternating (Qᵀ * Pᵀ) = _
  rw [h]
  have := (detRowAlternating : (Fin k → R) [⋀^Fin k]→ₗ[R] R).toMultilinearMap.map_sum
    (fun i l => Q l i • Pᵀ l)
  simp only [AlternatingMap.coe_multilinearMap] at this
  rw [this]
  refine Finset.sum_congr rfl fun f _ => ?_
  have h2 := (detRowAlternating : (Fin k → R) [⋀^Fin k]→ₗ[R] R).toMultilinearMap.map_smul_univ
    (fun i => Q (f i) i) (fun i => Pᵀ (f i))
  simp only [AlternatingMap.coe_multilinearMap] at h2
  rw [h2, smul_eq_mul]
  congr 1
  rw [← det_transpose]
  rfl

theorem minorsIdeal_mul_right_le [Fintype n] [DecidableEq n] (A : Matrix m n R) (C : Matrix n p R)
    (k : ℕ) : minorsIdeal (A * C) k ≤ minorsIdeal A k := by
  rw [minorsIdeal, Ideal.span_le]
  rintro _ ⟨r, c, rfl⟩
  have : (A * C).submatrix r c = A.submatrix r id * C.submatrix id c := by
    ext i j; simp [Matrix.mul_apply]
  rw [this, minorsIdeal_det_mul_eq_sum]
  refine Ideal.sum_mem _ fun f _ => Ideal.mul_mem_left _ _ ?_
  rw [submatrix_submatrix]
  exact det_submatrix_mem_minorsIdeal A r (id ∘ f)

theorem minorsIdeal_transpose_le (A : Matrix m n R) (k : ℕ) :
    minorsIdeal Aᵀ k ≤ minorsIdeal A k := by
  rw [minorsIdeal, Ideal.span_le]
  rintro _ ⟨r, c, rfl⟩
  rw [← det_transpose, transpose_submatrix, transpose_transpose]
  exact det_submatrix_mem_minorsIdeal A c r

theorem minorsIdeal_transpose (A : Matrix m n R) (k : ℕ) : minorsIdeal Aᵀ k = minorsIdeal A k := by
  refine le_antisymm (minorsIdeal_transpose_le A k) ?_
  have h := minorsIdeal_transpose_le Aᵀ k
  rwa [transpose_transpose] at h

theorem minorsIdeal_mul_left_le [Fintype m] [DecidableEq m] (B : Matrix p m R) (A : Matrix m n R)
    (k : ℕ) : minorsIdeal (B * A) k ≤ minorsIdeal A k := by
  rw [← minorsIdeal_transpose, transpose_mul, ← minorsIdeal_transpose A]
  exact minorsIdeal_mul_right_le _ _ k

theorem minorsIdeal_map (f : R →+* S) (A : Matrix m n R) (k : ℕ) :
    (minorsIdeal A k).map f = minorsIdeal (A.map f) k := by
  rw [minorsIdeal, Ideal.map_span, minorsIdeal]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨r, c, rfl⟩, rfl⟩
    exact ⟨r, c, by rw [RingHom.map_det]; rfl⟩
  · rintro ⟨r, c, rfl⟩
    exact ⟨_, ⟨r, c, rfl⟩, by rw [RingHom.map_det]; rfl⟩

theorem minorsIdeal_zero (A : Matrix m n R) : minorsIdeal A 0 = ⊤ := by
  rw [eq_top_iff, ← Ideal.span_singleton_one, Ideal.span_le, Set.singleton_subset_iff]
  have := det_submatrix_mem_minorsIdeal A (k := 0) Fin.elim0 Fin.elim0
  simpa using this

end Together.Embedded
