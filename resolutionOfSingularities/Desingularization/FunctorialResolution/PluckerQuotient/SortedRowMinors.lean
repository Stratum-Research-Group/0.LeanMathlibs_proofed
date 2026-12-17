import Desingularization.FunctorialResolution.PluckerCoordinates.RowMinors
namespace Desingularization.FunctorialResolution.PluckerQuotient

open Matrix Desingularization.FunctorialResolution.PluckerCoordinates

noncomputable section

variable {dl n : ℕ}

instance instDecidableEqOrderEmbeddingFin : DecidableEq (Fin dl ↪o Fin n) := fun s t =>
  decidable_of_iff ((s : Fin dl → Fin n) = t) DFunLike.coe_fn_eq

instance instFintypeOrderEmbeddingFin : Fintype (Fin dl ↪o Fin n) :=
  Fintype.ofInjective (fun s : Fin dl ↪o Fin n => (s : Fin dl → Fin n)) DFunLike.coe_injective

def sortedIndexEquiv (dl n : ℕ) : Fin (Fintype.card (Fin dl ↪o Fin n)) ≃ (Fin dl ↪o Fin n) := (Fintype.equivFin _).symm

lemma exists_row_not_mem_range_of_ne (s t : Fin dl ↪o Fin n) (h : s ≠ t) : ∃ k, ∀ j, s k ≠ t j := by
  by_contra hc
  push Not at hc
  apply h
  have hsub : Set.range s ⊆ Set.range t := by
    rintro _ ⟨k, rfl⟩
    obtain ⟨j, hj⟩ := hc k
    exact ⟨j, hj.symm⟩
  have hcard : (Set.range t).ncard ≤ (Set.range s).ncard := by
    rw [Set.ncard_range_of_injective t.injective, Set.ncard_range_of_injective s.injective]
  exact OrderEmbedding.range_inj.mp (Set.eq_of_subset_of_ncard_le hsub hcard (Set.toFinite _))

variable {D : Type*} [CommRing D]

def exteriorPowerMatrix (dl : ℕ) (M : Matrix (Fin n) (Fin n) D) : Matrix (Fin dl ↪o Fin n) (Fin dl ↪o Fin n) D :=
  Matrix.of fun s t => (M.submatrix s t).det

def pluckerVector (A : Matrix (Fin n) (Fin dl) D) : (Fin dl ↪o Fin n) → D := fun s => rowMinor A s

lemma det_submatrix_one_orderEmbedding (s t : Fin dl ↪o Fin n) :
    ((1 : Matrix (Fin n) (Fin n) D).submatrix s t).det = if s = t then 1 else 0 := by
  split_ifs with hst
  · subst hst
    rw [Matrix.submatrix_one _ s.injective, Matrix.det_one]
  · obtain ⟨k, hk⟩ := exists_row_not_mem_range_of_ne s t hst
    exact Matrix.det_eq_zero_of_row_eq_zero k fun j => by
      simp [Matrix.submatrix_apply, Matrix.one_apply, hk j]

private lemma rowMinor_comp_perm (A : Matrix (Fin n) (Fin dl) D) (f : Fin dl → Fin n)
    (σ : Equiv.Perm (Fin dl)) :
    rowMinor A (f ∘ σ) = (Equiv.Perm.sign σ : D) * rowMinor A f := by
  unfold rowMinor
  have : A.submatrix (f ∘ σ) id = (A.submatrix f id).submatrix σ id := rfl
  rw [this, Matrix.det_permute]

private lemma rowMinor_eq_zero_of_not_injective (A : Matrix (Fin n) (Fin dl) D) {f : Fin dl → Fin n}
    (hf : ¬ Function.Injective f) : rowMinor A f = 0 := by
  unfold Function.Injective at hf
  push Not at hf
  obtain ⟨i, j, hij, hne⟩ := hf
  unfold rowMinor
  exact Matrix.det_zero_of_row_eq hne (by funext k; simp [Matrix.submatrix_apply, hij])

private lemma exists_sorted_comp_perm {f : Fin dl → Fin n} (hf : Function.Injective f) :
    ∃ (t : Fin dl ↪o Fin n) (σ : Equiv.Perm (Fin dl)), (t : Fin dl → Fin n) ∘ σ = f := by
  classical
  have hS : (Finset.univ.image f).card = dl := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  set t := (Finset.univ.image f).orderEmbOfFin hS
  have hmem : ∀ k, ∃ j, t j = f k := by
    intro k
    have hk : f k ∈ Set.range t := by
      rw [Finset.range_orderEmbOfFin]
      simp
    exact hk
  choose g hg using hmem
  have hginj : Function.Injective g := by
    intro a b hab
    apply hf
    rw [← hg a, ← hg b, hab]
  refine ⟨t, Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj), ?_⟩
  funext k
  exact hg k

private lemma det_mul_eq_sum_sorted_minors (B : Matrix (Fin dl) (Fin n) D) (A : Matrix (Fin n) (Fin dl) D) :
    (B * A).det = ∑ t : Fin dl ↪o Fin n, (B.submatrix id t).det * rowMinor A t := by
  classical
  rw [det_mul_eq_sum_rowMinor]
  have hR : ∀ t : Fin dl ↪o Fin n, (B.submatrix id t).det * rowMinor A t
      = ∑ σ : Equiv.Perm (Fin dl), (∏ k, B k (((t : Fin dl → Fin n) ∘ σ) k)) *
          rowMinor A ((t : Fin dl → Fin n) ∘ σ) := by
    intro t
    rw [← Matrix.det_transpose, Matrix.det_apply', Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [rowMinor_comp_perm]
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id, Function.comp_apply]
    ring
  simp_rw [hR]
  rw [← Fintype.sum_prod_type']
  let φ : (Fin dl ↪o Fin n) × Equiv.Perm (Fin dl) → (Fin dl → Fin n) := fun p => (p.1 : Fin dl → Fin n) ∘ p.2
  have hφ : ∀ p ∈ (Finset.univ : Finset ((Fin dl ↪o Fin n) × Equiv.Perm (Fin dl))),
      ∀ q ∈ (Finset.univ : Finset ((Fin dl ↪o Fin n) × Equiv.Perm (Fin dl))), φ p = φ q → p = q := by
    rintro ⟨t, σ⟩ - ⟨t', σ'⟩ - hpq
    have hrange : Set.range t = Set.range t' := by
      have := congrArg Set.range hpq
      simpa [φ, EquivLike.range_comp] using this
    have htt : t = t' := OrderEmbedding.range_inj.mp hrange
    subst htt
    have hσ : σ = σ' := by
      ext k
      exact congrArg Fin.val (t.injective (congrFun hpq k))
    rw [hσ]
  have himg := Finset.sum_image (f := fun f : Fin dl → Fin n => (∏ k, B k (f k)) * rowMinor A f) hφ
  rw [← himg]
  refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
  intro f _ hf
  have hninj : ¬ Function.Injective f := by
    intro hinj
    apply hf
    obtain ⟨t, σ, htσ⟩ := exists_sorted_comp_perm hinj
    exact Finset.mem_image.mpr ⟨(t, σ), Finset.mem_univ _, htσ⟩
  simp [rowMinor_eq_zero_of_not_injective A hninj]

lemma rowMinor_eq_sum_sorted (A : Matrix (Fin n) (Fin dl) D) (f : Fin dl → Fin n) :
    rowMinor A f = ∑ t : Fin dl ↪o Fin n, rowMinor ((1 : Matrix (Fin n) (Fin n) D).submatrix id t) f * rowMinor A t := by
  have hA : A.submatrix f id = (1 : Matrix (Fin n) (Fin n) D).submatrix f id * A := by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply]
  have h := det_mul_eq_sum_sorted_minors ((1 : Matrix (Fin n) (Fin n) D).submatrix f id) A
  rw [← hA] at h
  exact h

theorem rowMinor_mul (M : Matrix (Fin n) (Fin n) D) (A : Matrix (Fin n) (Fin dl) D) (s : Fin dl → Fin n) :
    rowMinor (M * A) s = ∑ t : Fin dl ↪o Fin n, (M.submatrix s t).det * rowMinor A t := by
  exact det_mul_eq_sum_sorted_minors (M.submatrix s id) A

lemma pluckerVector_mul (M : Matrix (Fin n) (Fin n) D) (A : Matrix (Fin n) (Fin dl) D) :
    pluckerVector (M * A) = (exteriorPowerMatrix dl M) *ᵥ pluckerVector A := by
  funext s
  simp only [pluckerVector, Matrix.mulVec, dotProduct, exteriorPowerMatrix, Matrix.of_apply]
  exact rowMinor_mul M A s

lemma exteriorPowerMatrix_mul (M N : Matrix (Fin n) (Fin n) D) : exteriorPowerMatrix dl (M * N) = exteriorPowerMatrix dl M * exteriorPowerMatrix dl N := by
  ext s t
  simp only [exteriorPowerMatrix, Matrix.mul_apply, Matrix.of_apply]
  exact rowMinor_mul M (N.submatrix id t) s

lemma exteriorPowerMatrix_one : exteriorPowerMatrix dl (1 : Matrix (Fin n) (Fin n) D) = 1 := by
  ext s t
  simp only [exteriorPowerMatrix, Matrix.of_apply, det_submatrix_one_orderEmbedding, Matrix.one_apply]

lemma exteriorPowerMatrix_isDiag {M : Matrix (Fin n) (Fin n) D} (hM : M.IsDiag) : (exteriorPowerMatrix dl M).IsDiag := by
  intro s t hst
  obtain ⟨k, hk⟩ := exists_row_not_mem_range_of_ne s t hst
  simp only [exteriorPowerMatrix, Matrix.of_apply]
  exact Matrix.det_eq_zero_of_row_eq_zero k fun j => hM (hk j)

lemma map_rowMinor {D' : Type*} [CommRing D'] (φ : D →+* D') (A : Matrix (Fin n) (Fin dl) D) (s : Fin dl → Fin n) :
    φ (rowMinor A s) = rowMinor (A.map φ) s := by
  unfold rowMinor
  rw [RingHom.map_det]
  rfl

lemma exists_sorted_rowMinor_combination_eq_one {A : Matrix (Fin n) (Fin dl) D} (hA : ∃ B : Matrix (Fin dl) (Fin n) D, B * A = 1) :
    ∃ b : (Fin dl ↪o Fin n) → D, ∑ s, b s * rowMinor A s = 1 := by
  obtain ⟨B, hB⟩ := hA
  refine ⟨fun s => (B.submatrix id s).det, ?_⟩
  rw [← det_mul_eq_sum_sorted_minors, hB, Matrix.det_one]

lemma eq_of_mul_eq_of_unimodular {ι : Type*} [Fintype ι] {v : ι → D} {b : ι → D} (hb : ∑ s, b s * v s = 1) {c c' : D}
    (h : ∀ s, c * v s = c' * v s) : c = c' := by
  calc c = c * ∑ s, b s * v s := by rw [hb, mul_one]
    _ = ∑ s, b s * (c * v s) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by ring
    _ = ∑ s, b s * (c' * v s) := by simp_rw [h]
    _ = c' * ∑ s, b s * v s := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by ring
    _ = c' := by rw [hb, mul_one]

end

end Desingularization.FunctorialResolution.PluckerQuotient
