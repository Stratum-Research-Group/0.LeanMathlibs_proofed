import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.LowDegreeCoefficients
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.DifferentialIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {σ σ' : Type}

noncomputable def leftExponent (e : (σ ⊕ σ') →₀ ℕ) : σ →₀ ℕ := (Finsupp.sumFinsuppEquivProdFinsupp e).1
noncomputable def rightExponent (e : (σ ⊕ σ') →₀ ℕ) : σ' →₀ ℕ := (Finsupp.sumFinsuppEquivProdFinsupp e).2

@[simp] theorem leftExponent_apply (e : (σ ⊕ σ') →₀ ℕ) (i : σ) : leftExponent e i = e (Sum.inl i) := rfl
@[simp] theorem rightExponent_apply (e : (σ ⊕ σ') →₀ ℕ) (i : σ') : rightExponent e i = e (Sum.inr i) := rfl
theorem leftExponent_add (e e' : (σ ⊕ σ') →₀ ℕ) : leftExponent (e + e') = leftExponent e + leftExponent e' := by ext; simp
theorem rightExponent_add (e e' : (σ ⊕ σ') →₀ ℕ) : rightExponent (e + e') = rightExponent e + rightExponent e' := by ext; simp
@[simp] theorem leftExponent_zero : leftExponent (0 : (σ ⊕ σ') →₀ ℕ) = 0 := by ext; simp
@[simp] theorem rightExponent_zero : rightExponent (0 : (σ ⊕ σ') →₀ ℕ) = 0 := by ext; simp
theorem eq_of_leftExponent_eq_of_rightExponent_eq {e e' : (σ ⊕ σ') →₀ ℕ} (h1 : leftExponent e = leftExponent e') (h2 : rightExponent e = rightExponent e') : e = e' :=
  Finsupp.sumFinsuppEquivProdFinsupp.injective (Prod.ext h1 h2)
theorem leftExponent_single_inl (i : σ) (m : ℕ) : leftExponent (Finsupp.single (Sum.inl i : σ ⊕ σ') m) = Finsupp.single i m := by
  classical
  ext j; rw [leftExponent_apply, Finsupp.single_apply, Finsupp.single_apply]; simp
theorem rightExponent_single_inl (i : σ) (m : ℕ) : rightExponent (Finsupp.single (Sum.inl i : σ ⊕ σ') m) = 0 := by
  ext j; simp [Finsupp.single_apply]
theorem leftExponent_single_inr (i : σ') (m : ℕ) : leftExponent (Finsupp.single (Sum.inr i : σ ⊕ σ') m) = 0 := by
  ext j; simp [Finsupp.single_apply]
theorem rightExponent_single_inr (i : σ') (m : ℕ) : rightExponent (Finsupp.single (Sum.inr i : σ ⊕ σ') m) = Finsupp.single i m := by
  classical
  ext j; rw [rightExponent_apply, Finsupp.single_apply, Finsupp.single_apply]; simp

open Classical in
def IsTriangular (H : MvPowerSeries (σ ⊕ σ') K) (a : σ →₀ ℕ) (b : σ' →₀ ℕ) : Prop :=
  (∀ e, coeff e H ≠ 0 → a ≤ leftExponent e ∧ Finsupp.degree b ≤ Finsupp.degree (rightExponent e)) ∧
  (∀ e, leftExponent e = a → coeff e H = if rightExponent e = b then 1 else 0)

theorem isTriangular_one : IsTriangular (1 : MvPowerSeries (σ ⊕ σ') K) 0 0 := by
  classical
  constructor
  · intro e _; exact ⟨zero_le, by simp⟩
  · intro e he
    rw [coeff_one]
    by_cases h : rightExponent e = 0
    · have : e = 0 := eq_of_leftExponent_eq_of_rightExponent_eq (by simp [he]) (by simp [h])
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
    rw [← hpe, leftExponent_add, rightExponent_add, map_add, map_add]
    exact ⟨add_le_add q₁.1 q₂.1, add_le_add q₁.2 q₂.2⟩
  · intro e he
    let e₁ : (σ ⊕ σ') →₀ ℕ := Finsupp.sumFinsuppEquivProdFinsupp.symm (a₁, b₁)
    let e₂ : (σ ⊕ σ') →₀ ℕ := Finsupp.sumFinsuppEquivProdFinsupp.symm (a₂, b₂)
    have ha₁ : leftExponent e₁ = a₁ := by simp [leftExponent, e₁]
    have hb₁ : rightExponent e₁ = b₁ := by simp [rightExponent, e₁]
    have ha₂ : leftExponent e₂ = a₂ := by simp [leftExponent, e₂]
    have hb₂ : rightExponent e₂ = b₂ := by simp [rightExponent, e₂]
    have iff₁ : ∀ x, x = e₁ ↔ leftExponent x = a₁ ∧ rightExponent x = b₁ := fun x =>
      ⟨by rintro rfl; exact ⟨ha₁, hb₁⟩, fun h => eq_of_leftExponent_eq_of_rightExponent_eq (h.1.trans ha₁.symm) (h.2.trans hb₁.symm)⟩
    have iff₂ : ∀ x, x = e₂ ↔ leftExponent x = a₂ ∧ rightExponent x = b₂ := fun x =>
      ⟨by rintro rfl; exact ⟨ha₂, hb₂⟩, fun h => eq_of_leftExponent_eq_of_rightExponent_eq (h.1.trans ha₂.symm) (h.2.trans hb₂.symm)⟩
    have key : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal e, coeff p.1 H₁ * coeff p.2 H₂ =
        coeff p.1 (monomial e₁ (1 : K)) * coeff p.2 (monomial e₂ (1 : K)) := by
      intro p hp
      have hpe := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      have hsum : leftExponent p.1 + leftExponent p.2 = a₁ + a₂ := by rw [← leftExponent_add, hpe, he]
      rw [coeff_monomial, coeff_monomial]
      by_cases h : leftExponent p.1 = a₁
      · have h' : leftExponent p.2 = a₂ := by rw [h] at hsum; exact add_left_cancel hsum
        rw [h₁.2 _ h, h₂.2 _ h']
        simp only [iff₁, iff₂, h, h', true_and]
      · have hn₁ : p.1 ≠ e₁ := fun h0 => h ((iff₁ _).mp h0).1
        by_cases hle : a₁ ≤ leftExponent p.1
        · have hn : ¬ a₂ ≤ leftExponent p.2 := by
            intro h2
            apply h
            apply le_antisymm _ hle
            have : leftExponent p.1 + a₂ ≤ a₁ + a₂ := by rw [← hsum]; exact add_le_add le_rfl h2
            exact le_of_add_le_add_right this
          have hz : coeff p.2 H₂ = 0 := by
            by_contra hz; exact hn (h₂.1 _ hz).1
          have hn₂ : p.2 ≠ e₂ := fun h0 => hn (((iff₂ _).mp h0).1 ▸ le_rfl)
          simp [hz, hn₂]
        · have hz : coeff p.1 H₁ = 0 := by
            by_contra hz; exact hle (h₁.1 _ hz).1
          simp [hz, hn₁]
    rw [coeff_mul, Finset.sum_congr rfl key, ← coeff_mul, monomial_mul_monomial, one_mul, coeff_monomial]
    by_cases hb : rightExponent e = b₁ + b₂
    · have : e = e₁ + e₂ := eq_of_leftExponent_eq_of_rightExponent_eq (by rw [leftExponent_add, ha₁, ha₂, he]) (by rw [rightExponent_add, hb₁, hb₂, hb])
      simp [this, rightExponent_add, hb₁, hb₂]
    · have : e ≠ e₁ + e₂ := by
        rintro rfl; apply hb; rw [rightExponent_add, hb₁, hb₂]
      simp [this, hb]

theorem IsTriangular.pow {H : MvPowerSeries (σ ⊕ σ') K} {a : σ →₀ ℕ} {b : σ' →₀ ℕ} (h : IsTriangular H a b) (m : ℕ) :
    IsTriangular (H ^ m) (m • a) (m • b) := by
  induction m with
  | zero => simpa using (isTriangular_one (K := K))
  | succ m ih => rw [pow_succ, succ_nsmul, succ_nsmul]; exact ih.mul h
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.DifferentialIdeals
