import Mathlib

open MvPowerSeries
universe u
namespace Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets

variable {R : Type u} [CommRing R] {σ : Type} [DecidableEq σ]

noncomputable def inlPart (M : σ ⊕ σ →₀ ℕ) : σ →₀ ℕ := M.comapDomain Sum.inl Sum.inl_injective.injOn

noncomputable def inrPart (M : σ ⊕ σ →₀ ℕ) : σ →₀ ℕ := M.comapDomain Sum.inr Sum.inr_injective.injOn

@[simp] lemma inlPart_apply (M : σ ⊕ σ →₀ ℕ) (s : σ) : inlPart M s = M (Sum.inl s) := rfl

@[simp] lemma inrPart_apply (M : σ ⊕ σ →₀ ℕ) (s : σ) : inrPart M s = M (Sum.inr s) := rfl

@[simp] lemma inlPart_add (M N : σ ⊕ σ →₀ ℕ) : inlPart (M + N) = inlPart M + inlPart N := by
  ext s
  simp

@[simp] lemma inrPart_add (M N : σ ⊕ σ →₀ ℕ) : inrPart (M + N) = inrPart M + inrPart N := by
  ext s
  simp

@[simp] lemma inlPart_sumElim (A B : σ →₀ ℕ) : inlPart (Finsupp.sumElim A B) = A := by
  ext s
  simp

@[simp] lemma inrPart_sumElim (A B : σ →₀ ℕ) : inrPart (Finsupp.sumElim A B) = B := by
  ext s
  simp

lemma sumElim_inlPart_inrPart (M : σ ⊕ σ →₀ ℕ) : Finsupp.sumElim (inlPart M) (inrPart M) = M := by
  ext (s | s) <;> simp

@[simp] lemma inlPart_zero : inlPart (0 : σ ⊕ σ →₀ ℕ) = 0 := by
  ext s
  simp

@[simp] lemma inrPart_zero : inrPart (0 : σ ⊕ σ →₀ ℕ) = 0 := by
  ext s
  simp

noncomputable def uncurry (F : MvPowerSeries σ (MvPowerSeries σ R)) : MvPowerSeries (σ ⊕ σ) R :=
  fun M => coeff (inlPart M) (coeff (inrPart M) F)

lemma coeff_uncurry (F : MvPowerSeries σ (MvPowerSeries σ R)) (M : σ ⊕ σ →₀ ℕ) :
    coeff M (uncurry F) = coeff (inlPart M) (coeff (inrPart M) F) := rfl

lemma uncurry_mul (F1 F2 : MvPowerSeries σ (MvPowerSeries σ R)) :
    uncurry (F1 * F2) = uncurry F1 * uncurry F2 := by
  ext M
  rw [coeff_uncurry, coeff_mul, map_sum, coeff_mul]
  simp_rw [coeff_mul]
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun pq => (Finsupp.sumElim pq.2.1 pq.1.1, Finsupp.sumElim pq.2.2 pq.1.2))
    (fun P => ((inrPart P.1, inrPart P.2), (inlPart P.1, inlPart P.2))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ h
    simp only [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal] at h ⊢
    rw [← sumElim_inlPart_inrPart M, ← h.1, ← h.2]
    ext (s | s) <;> simp
  · rintro ⟨P, Q⟩ h
    simp only [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal] at h ⊢
    rw [← h]
    simp
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ _
    simp
  · rintro ⟨P, Q⟩ _
    simp [sumElim_inlPart_inrPart]
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ _
    simp [coeff_uncurry]

noncomputable def uncurryRingHom : MvPowerSeries σ (MvPowerSeries σ R) →+* MvPowerSeries (σ ⊕ σ) R where
  toFun := uncurry
  map_one' := by
    ext M
    rw [coeff_uncurry, coeff_one, coeff_one]
    by_cases h : M = 0
    · subst h; simp
    · have : ¬ (inlPart M = 0 ∧ inrPart M = 0) := by
        rintro ⟨h1, h2⟩; apply h; rw [← sumElim_inlPart_inrPart M, h1, h2]; ext (s | s) <;> simp
      by_cases h2 : inrPart M = 0
      · rw [if_pos h2, coeff_one, if_neg (fun h1 => this ⟨h1, h2⟩), if_neg h]
      · rw [if_neg h2, map_zero, if_neg h]
  map_mul' := uncurry_mul
  map_zero' := by ext M; simp [coeff_uncurry]
  map_add' F1 F2 := by ext M; simp [coeff_uncurry]

lemma coeff_uncurryRingHom (F : MvPowerSeries σ (MvPowerSeries σ R)) (M : σ ⊕ σ →₀ ℕ) :
    coeff M (uncurryRingHom F) = coeff (inlPart M) (coeff (inrPart M) F) := rfl

lemma eq_iff_inlPart_eq_and_inrPart_eq (M N : σ ⊕ σ →₀ ℕ) : M = N ↔ inlPart M = inlPart N ∧ inrPart M = inrPart N :=
  ⟨fun h => by subst h; simp, fun ⟨h1, h2⟩ => by rw [← sumElim_inlPart_inrPart M, ← sumElim_inlPart_inrPart N, h1, h2]⟩

@[simp] lemma inlPart_single_inl (m : σ) (k : ℕ) :
    inlPart (Finsupp.single (Sum.inl m) k) = Finsupp.single m k := by
  ext s
  simp [Finsupp.single_apply]

@[simp] lemma inrPart_single_inl (m : σ) (k : ℕ) : inrPart (Finsupp.single (Sum.inl m) k) = 0 := by
  ext s
  simp

@[simp] lemma inlPart_single_inr (m : σ) (k : ℕ) : inlPart (Finsupp.single (Sum.inr m) k) = 0 := by
  ext s
  simp

@[simp] lemma inrPart_single_inr (m : σ) (k : ℕ) :
    inrPart (Finsupp.single (Sum.inr m) k) = Finsupp.single m k := by
  ext s
  simp [Finsupp.single_apply]

lemma uncurryRingHom_C_C (r : R) : uncurryRingHom (C (C r) : MvPowerSeries σ (MvPowerSeries σ R)) = C r := by
  ext M
  rw [coeff_uncurryRingHom, coeff_C, coeff_C]
  simp only [eq_iff_inlPart_eq_and_inrPart_eq M]
  by_cases h2 : inrPart M = 0 <;> by_cases h1 : inlPart M = 0 <;> simp [h1, h2, coeff_C]

lemma uncurryRingHom_C_X (m : σ) :
    uncurryRingHom (C (X m) : MvPowerSeries σ (MvPowerSeries σ R)) = X (Sum.inl m) := by
  ext M
  rw [coeff_uncurryRingHom, coeff_C, coeff_X]
  simp only [eq_iff_inlPart_eq_and_inrPart_eq M]
  by_cases h2 : inrPart M = 0 <;> by_cases h1 : inlPart M = Finsupp.single m 1 <;> simp [h1, h2, coeff_X]

lemma uncurryRingHom_X (m : σ) : uncurryRingHom (X m : MvPowerSeries σ (MvPowerSeries σ R)) = X (Sum.inr m) := by
  ext M
  rw [coeff_uncurryRingHom, coeff_X, coeff_X]
  simp only [eq_iff_inlPart_eq_and_inrPart_eq M]
  by_cases h2 : inrPart M = Finsupp.single m 1 <;> by_cases h1 : inlPart M = 0 <;> simp [h1, h2, coeff_one]

end Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets
