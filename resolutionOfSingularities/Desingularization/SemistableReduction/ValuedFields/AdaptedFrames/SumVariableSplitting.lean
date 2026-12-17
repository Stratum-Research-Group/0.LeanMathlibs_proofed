import Mathlib
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckMapConstruction

variable {R : Type u} [CommRing R] {σ : Type} [DecidableEq σ]

noncomputable def leftPart (M : σ ⊕ σ →₀ ℕ) : σ →₀ ℕ := M.comapDomain Sum.inl Sum.inl_injective.injOn

noncomputable def rightPart (M : σ ⊕ σ →₀ ℕ) : σ →₀ ℕ := M.comapDomain Sum.inr Sum.inr_injective.injOn

@[simp] lemma leftPart_apply (M : σ ⊕ σ →₀ ℕ) (s : σ) : leftPart M s = M (Sum.inl s) := rfl

@[simp] lemma rightPart_apply (M : σ ⊕ σ →₀ ℕ) (s : σ) : rightPart M s = M (Sum.inr s) := rfl

@[simp] lemma leftPart_add (M N : σ ⊕ σ →₀ ℕ) : leftPart (M + N) = leftPart M + leftPart N := by
  ext s; simp

@[simp] lemma rightPart_add (M N : σ ⊕ σ →₀ ℕ) : rightPart (M + N) = rightPart M + rightPart N := by
  ext s; simp

@[simp] lemma leftPart_sumElim (A B : σ →₀ ℕ) : leftPart (Finsupp.sumElim A B) = A := by
  ext s; simp

@[simp] lemma rightPart_sumElim (A B : σ →₀ ℕ) : rightPart (Finsupp.sumElim A B) = B := by
  ext s; simp

lemma sumElim_leftPart_rightPart (M : σ ⊕ σ →₀ ℕ) : Finsupp.sumElim (leftPart M) (rightPart M) = M := by
  ext (s | s) <;> simp

@[simp] lemma leftPart_zero : leftPart (0 : σ ⊕ σ →₀ ℕ) = 0 := by
  ext s; simp

@[simp] lemma rightPart_zero : rightPart (0 : σ ⊕ σ →₀ ℕ) = 0 := by
  ext s; simp

noncomputable def actionFun (F : MvPowerSeries σ (MvPowerSeries σ R)) : MvPowerSeries (σ ⊕ σ) R :=
  fun M => coeff (leftPart M) (coeff (rightPart M) F)

lemma coeff_twistFun (F : MvPowerSeries σ (MvPowerSeries σ R)) (M : σ ⊕ σ →₀ ℕ) :
    coeff M (actionFun F) = coeff (leftPart M) (coeff (rightPart M) F) := rfl

lemma twistFun_mul (F1 F2 : MvPowerSeries σ (MvPowerSeries σ R)) :
    actionFun (F1 * F2) = actionFun F1 * actionFun F2 := by
  ext M
  rw [coeff_twistFun, coeff_mul, map_sum, coeff_mul]
  simp_rw [coeff_mul]
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun pq => (Finsupp.sumElim pq.2.1 pq.1.1, Finsupp.sumElim pq.2.2 pq.1.2))
    (fun P => ((rightPart P.1, rightPart P.2), (leftPart P.1, leftPart P.2))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ h
    simp only [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal] at h ⊢
    rw [← sumElim_leftPart_rightPart M, ← h.1, ← h.2]
    ext (s | s) <;> simp
  · rintro ⟨P, Q⟩ h
    simp only [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal] at h ⊢
    rw [← h]; simp
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ _; simp
  · rintro ⟨P, Q⟩ _; simp [sumElim_leftPart_rightPart]
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ _
    simp [coeff_twistFun]

noncomputable def actionMap : MvPowerSeries σ (MvPowerSeries σ R) →+* MvPowerSeries (σ ⊕ σ) R where
  toFun := actionFun
  map_one' := by
    ext M
    rw [coeff_twistFun, coeff_one, coeff_one]
    by_cases h : M = 0
    · subst h; simp
    · have : ¬ (leftPart M = 0 ∧ rightPart M = 0) := by
        rintro ⟨h1, h2⟩; apply h; rw [← sumElim_leftPart_rightPart M, h1, h2]; ext (s | s) <;> simp
      by_cases h2 : rightPart M = 0
      · rw [if_pos h2, coeff_one, if_neg (fun h1 => this ⟨h1, h2⟩), if_neg h]
      · rw [if_neg h2, map_zero, if_neg h]
  map_mul' := twistFun_mul
  map_zero' := by ext M; simp [coeff_twistFun]
  map_add' F1 F2 := by ext M; simp [coeff_twistFun]

lemma coeff_twistMap (F : MvPowerSeries σ (MvPowerSeries σ R)) (M : σ ⊕ σ →₀ ℕ) :
    coeff M (actionMap F) = coeff (leftPart M) (coeff (rightPart M) F) := rfl

lemma eq_iff_leftPart_rightPart (M N : σ ⊕ σ →₀ ℕ) : M = N ↔ leftPart M = leftPart N ∧ rightPart M = rightPart N :=
  ⟨fun h => by subst h; simp, fun ⟨h1, h2⟩ => by rw [← sumElim_leftPart_rightPart M, ← sumElim_leftPart_rightPart N, h1, h2]⟩

@[simp] lemma leftPart_single_inl (m : σ) (k : ℕ) :
    leftPart (Finsupp.single (Sum.inl m) k) = Finsupp.single m k := by
  ext s; simp [Finsupp.single_apply]

@[simp] lemma rightPart_single_inl (m : σ) (k : ℕ) : rightPart (Finsupp.single (Sum.inl m) k) = 0 := by
  ext s; simp

@[simp] lemma leftPart_single_inr (m : σ) (k : ℕ) : leftPart (Finsupp.single (Sum.inr m) k) = 0 := by
  ext s; simp

@[simp] lemma rightPart_single_inr (m : σ) (k : ℕ) :
    rightPart (Finsupp.single (Sum.inr m) k) = Finsupp.single m k := by
  ext s; simp [Finsupp.single_apply]

lemma twistMap_C_C (r : R) : actionMap (C (C r) : MvPowerSeries σ (MvPowerSeries σ R)) = C r := by
  ext M
  rw [coeff_twistMap, coeff_C, coeff_C]
  simp only [eq_iff_leftPart_rightPart M]
  by_cases h2 : rightPart M = 0 <;> by_cases h1 : leftPart M = 0 <;> simp [h1, h2, coeff_C]

lemma twistMap_C_X (m : σ) :
    actionMap (C (X m) : MvPowerSeries σ (MvPowerSeries σ R)) = X (Sum.inl m) := by
  ext M
  rw [coeff_twistMap, coeff_C, coeff_X]
  simp only [eq_iff_leftPart_rightPart M]
  by_cases h2 : rightPart M = 0 <;> by_cases h1 : leftPart M = Finsupp.single m 1 <;> simp [h1, h2, coeff_X]

lemma twistMap_X (m : σ) : actionMap (X m : MvPowerSeries σ (MvPowerSeries σ R)) = X (Sum.inr m) := by
  ext M
  rw [coeff_twistMap, coeff_X, coeff_X]
  simp only [eq_iff_leftPart_rightPart M]
  by_cases h2 : rightPart M = Finsupp.single m 1 <;> by_cases h1 : leftPart M = 0 <;> simp [h1, h2, coeff_one]

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckMapConstruction
