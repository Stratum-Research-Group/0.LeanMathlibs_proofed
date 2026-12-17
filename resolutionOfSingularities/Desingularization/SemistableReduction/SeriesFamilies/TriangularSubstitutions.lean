import Desingularization.SemistableReduction.SeriesFamilies.LowDegreeCoefficients
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.TaylorCoeffIdeal
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {σ σ' : Type}

noncomputable def firstBlock (e : (σ ⊕ σ') →₀ ℕ) : σ →₀ ℕ := (Finsupp.sumFinsuppEquivProdFinsupp e).1
noncomputable def secondBlock (e : (σ ⊕ σ') →₀ ℕ) : σ' →₀ ℕ := (Finsupp.sumFinsuppEquivProdFinsupp e).2

@[simp] theorem firstBlock_apply (e : (σ ⊕ σ') →₀ ℕ) (i : σ) : firstBlock e i = e (Sum.inl i) := rfl
@[simp] theorem secondBlock_apply (e : (σ ⊕ σ') →₀ ℕ) (i : σ') : secondBlock e i = e (Sum.inr i) := rfl
theorem firstBlock_add (e e' : (σ ⊕ σ') →₀ ℕ) : firstBlock (e + e') = firstBlock e + firstBlock e' := by ext; simp
theorem secondBlock_add (e e' : (σ ⊕ σ') →₀ ℕ) : secondBlock (e + e') = secondBlock e + secondBlock e' := by ext; simp
@[simp] theorem firstBlock_zero : firstBlock (0 : (σ ⊕ σ') →₀ ℕ) = 0 := by ext; simp
@[simp] theorem secondBlock_zero : secondBlock (0 : (σ ⊕ σ') →₀ ℕ) = 0 := by ext; simp
theorem ext_of_firstBlock_secondBlock {e e' : (σ ⊕ σ') →₀ ℕ} (h1 : firstBlock e = firstBlock e') (h2 : secondBlock e = secondBlock e') : e = e' :=
  Finsupp.sumFinsuppEquivProdFinsupp.injective (Prod.ext h1 h2)
theorem firstBlock_single_inl (i : σ) (m : ℕ) : firstBlock (Finsupp.single (Sum.inl i : σ ⊕ σ') m) = Finsupp.single i m := by
  classical
  ext j; rw [firstBlock_apply, Finsupp.single_apply, Finsupp.single_apply]; simp
theorem secondBlock_single_inl (i : σ) (m : ℕ) : secondBlock (Finsupp.single (Sum.inl i : σ ⊕ σ') m) = 0 := by
  ext j; simp [Finsupp.single_apply]
theorem firstBlock_single_inr (i : σ') (m : ℕ) : firstBlock (Finsupp.single (Sum.inr i : σ ⊕ σ') m) = 0 := by
  ext j; simp [Finsupp.single_apply]
theorem secondBlock_single_inr (i : σ') (m : ℕ) : secondBlock (Finsupp.single (Sum.inr i : σ ⊕ σ') m) = Finsupp.single i m := by
  classical
  ext j; rw [secondBlock_apply, Finsupp.single_apply, Finsupp.single_apply]; simp

open Classical in
def IsTriangular (H : MvPowerSeries (σ ⊕ σ') K) (a : σ →₀ ℕ) (b : σ' →₀ ℕ) : Prop :=
  (∀ e, coeff e H ≠ 0 → a ≤ firstBlock e ∧ Finsupp.degree b ≤ Finsupp.degree (secondBlock e)) ∧
  (∀ e, firstBlock e = a → coeff e H = if secondBlock e = b then 1 else 0)

theorem isTriangular_one : IsTriangular (1 : MvPowerSeries (σ ⊕ σ') K) 0 0 := by
  classical
  constructor
  · intro e _; exact ⟨zero_le, by simp⟩
  · intro e he
    rw [coeff_one]
    by_cases h : secondBlock e = 0
    · have : e = 0 := ext_of_firstBlock_secondBlock (by simp [he]) (by simp [h])
      simp [this]
    · have : e ≠ 0 := by rintro rfl; simp at h
      simp [this, h]

theorem IsTriangular.mul {H₁ H₂ : MvPowerSeries (σ ⊕ σ') K} {a₁ a₂ : σ →₀ ℕ} {b₁ b₂ : σ' →₀ ℕ}
    (h₁ : IsTriangular H₁ a₁ b₁) (h₂ : IsTriangular H₂ a₂ b₂) : IsTriangular (H₁ * H₂) (a₁ + a₂) (b₁ + b₂) := by
  classical
  constructor
  · intro e he
    rw [coeff_mul] at he
    obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    have hpe := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have q₁ := h₁.1 p.1 (left_ne_zero_of_mul hne)
    have q₂ := h₂.1 p.2 (right_ne_zero_of_mul hne)
    rw [← hpe, firstBlock_add, secondBlock_add, map_add, map_add]
    exact ⟨add_le_add q₁.1 q₂.1, add_le_add q₁.2 q₂.2⟩
  · intro e he
    let e₁ : (σ ⊕ σ') →₀ ℕ := Finsupp.sumFinsuppEquivProdFinsupp.symm (a₁, b₁)
    let e₂ : (σ ⊕ σ') →₀ ℕ := Finsupp.sumFinsuppEquivProdFinsupp.symm (a₂, b₂)
    have ha₁ : firstBlock e₁ = a₁ := by simp [firstBlock, e₁]
    have hb₁ : secondBlock e₁ = b₁ := by simp [secondBlock, e₁]
    have ha₂ : firstBlock e₂ = a₂ := by simp [firstBlock, e₂]
    have hb₂ : secondBlock e₂ = b₂ := by simp [secondBlock, e₂]
    have iff₁ : ∀ x, x = e₁ ↔ firstBlock x = a₁ ∧ secondBlock x = b₁ := fun x =>
      ⟨by rintro rfl; exact ⟨ha₁, hb₁⟩, fun h => ext_of_firstBlock_secondBlock (h.1.trans ha₁.symm) (h.2.trans hb₁.symm)⟩
    have iff₂ : ∀ x, x = e₂ ↔ firstBlock x = a₂ ∧ secondBlock x = b₂ := fun x =>
      ⟨by rintro rfl; exact ⟨ha₂, hb₂⟩, fun h => ext_of_firstBlock_secondBlock (h.1.trans ha₂.symm) (h.2.trans hb₂.symm)⟩
    have key : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal e, coeff p.1 H₁ * coeff p.2 H₂ =
        coeff p.1 (monomial e₁ (1 : K)) * coeff p.2 (monomial e₂ (1 : K)) := by
      intro p hp
      have hpe := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      have hsum : firstBlock p.1 + firstBlock p.2 = a₁ + a₂ := by rw [← firstBlock_add, hpe, he]
      rw [coeff_monomial, coeff_monomial]
      by_cases h : firstBlock p.1 = a₁
      · have h' : firstBlock p.2 = a₂ := by rw [h] at hsum; exact add_left_cancel hsum
        rw [h₁.2 _ h, h₂.2 _ h']
        simp only [iff₁, iff₂, h, h', true_and]
      · have hn₁ : p.1 ≠ e₁ := fun h0 => h ((iff₁ _).mp h0).1
        by_cases hle : a₁ ≤ firstBlock p.1
        · have hn : ¬ a₂ ≤ firstBlock p.2 := by
            intro h2
            apply h
            apply le_antisymm _ hle
            have : firstBlock p.1 + a₂ ≤ a₁ + a₂ := by rw [← hsum]; exact add_le_add le_rfl h2
            exact le_of_add_le_add_right this
          have hz : coeff p.2 H₂ = 0 := by
            by_contra hz; exact hn (h₂.1 _ hz).1
          have hn₂ : p.2 ≠ e₂ := fun h0 => hn (((iff₂ _).mp h0).1 ▸ le_rfl)
          simp [hz, hn₂]
        · have hz : coeff p.1 H₁ = 0 := by
            by_contra hz; exact hle (h₁.1 _ hz).1
          simp [hz, hn₁]
    rw [coeff_mul, Finset.sum_congr rfl key, ← coeff_mul, monomial_mul_monomial, one_mul, coeff_monomial]
    by_cases hb : secondBlock e = b₁ + b₂
    · have : e = e₁ + e₂ := ext_of_firstBlock_secondBlock (by rw [firstBlock_add, ha₁, ha₂, he]) (by rw [secondBlock_add, hb₁, hb₂, hb])
      simp [this, secondBlock_add, hb₁, hb₂]
    · have : e ≠ e₁ + e₂ := by
        rintro rfl; apply hb; rw [secondBlock_add, hb₁, hb₂]
      simp [this, hb]

theorem IsTriangular.pow {H : MvPowerSeries (σ ⊕ σ') K} {a : σ →₀ ℕ} {b : σ' →₀ ℕ} (h : IsTriangular H a b) (m : ℕ) :
    IsTriangular (H ^ m) (m • a) (m • b) := by
  induction m with
  | zero => simpa using (isTriangular_one (K := K))
  | succ m ih => rw [pow_succ, succ_nsmul, succ_nsmul]; exact ih.mul h
end Desingularization.SemistableReduction.BallFamilies.TaylorCoeffIdeal
