import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.LowDegreeSeriesCoefficients
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.DerivativeIdeals
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {σ σ' : Type}

noncomputable def fstExponent (e : (σ ⊕ σ') →₀ ℕ) : σ →₀ ℕ := (Finsupp.sumFinsuppEquivProdFinsupp e).1
noncomputable def sndExponent (e : (σ ⊕ σ') →₀ ℕ) : σ' →₀ ℕ := (Finsupp.sumFinsuppEquivProdFinsupp e).2

@[simp] theorem fstExponent_apply (e : (σ ⊕ σ') →₀ ℕ) (i : σ) : fstExponent e i = e (Sum.inl i) := rfl
@[simp] theorem sndExponent_apply (e : (σ ⊕ σ') →₀ ℕ) (i : σ') : sndExponent e i = e (Sum.inr i) := rfl
theorem fstExponent_add (e e' : (σ ⊕ σ') →₀ ℕ) : fstExponent (e + e') = fstExponent e + fstExponent e' := by ext; simp
theorem sndExponent_add (e e' : (σ ⊕ σ') →₀ ℕ) : sndExponent (e + e') = sndExponent e + sndExponent e' := by ext; simp
@[simp] theorem fstExponent_zero : fstExponent (0 : (σ ⊕ σ') →₀ ℕ) = 0 := by ext; simp
@[simp] theorem sndExponent_zero : sndExponent (0 : (σ ⊕ σ') →₀ ℕ) = 0 := by ext; simp
theorem eq_of_fstExponent_eq_of_sndExponent_eq {e e' : (σ ⊕ σ') →₀ ℕ} (h1 : fstExponent e = fstExponent e') (h2 : sndExponent e = sndExponent e') : e = e' :=
  Finsupp.sumFinsuppEquivProdFinsupp.injective (Prod.ext h1 h2)
theorem fstExponent_single_inl (i : σ) (m : ℕ) : fstExponent (Finsupp.single (Sum.inl i : σ ⊕ σ') m) = Finsupp.single i m := by
  classical
  ext j; rw [fstExponent_apply, Finsupp.single_apply, Finsupp.single_apply]; simp
theorem sndExponent_single_inl (i : σ) (m : ℕ) : sndExponent (Finsupp.single (Sum.inl i : σ ⊕ σ') m) = 0 := by
  ext j; simp [Finsupp.single_apply]
theorem fstExponent_single_inr (i : σ') (m : ℕ) : fstExponent (Finsupp.single (Sum.inr i : σ ⊕ σ') m) = 0 := by
  ext j; simp [Finsupp.single_apply]
theorem sndExponent_single_inr (i : σ') (m : ℕ) : sndExponent (Finsupp.single (Sum.inr i : σ ⊕ σ') m) = Finsupp.single i m := by
  classical
  ext j; rw [sndExponent_apply, Finsupp.single_apply, Finsupp.single_apply]; simp

open Classical in
def HasLeadingMonomial (H : MvPowerSeries (σ ⊕ σ') K) (a : σ →₀ ℕ) (b : σ' →₀ ℕ) : Prop :=
  (∀ e, coeff e H ≠ 0 → a ≤ fstExponent e ∧ Finsupp.degree b ≤ Finsupp.degree (sndExponent e)) ∧
  (∀ e, fstExponent e = a → coeff e H = if sndExponent e = b then 1 else 0)

theorem triangular_one : HasLeadingMonomial (1 : MvPowerSeries (σ ⊕ σ') K) 0 0 := by
  classical
  constructor
  · intro e _; exact ⟨zero_le, by simp⟩
  · intro e he
    rw [coeff_one]
    by_cases h : sndExponent e = 0
    · have : e = 0 := eq_of_fstExponent_eq_of_sndExponent_eq (by simp [he]) (by simp [h])
      simp [this]
    · have : e ≠ 0 := by rintro rfl; simp at h
      simp [this, h]

theorem HasLeadingMonomial.mul {H₁ H₂ : MvPowerSeries (σ ⊕ σ') K} {a₁ a₂ : σ →₀ ℕ} {b₁ b₂ : σ' →₀ ℕ}
    (h₁ : HasLeadingMonomial H₁ a₁ b₁) (h₂ : HasLeadingMonomial H₂ a₂ b₂) : HasLeadingMonomial (H₁ * H₂) (a₁ + a₂) (b₁ + b₂) := by
  classical
  constructor
  · intro e he
    rw [coeff_mul] at he
    obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    have hpe := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have q₁ := h₁.1 p.1 (left_ne_zero_of_mul hne)
    have q₂ := h₂.1 p.2 (right_ne_zero_of_mul hne)
    rw [← hpe, fstExponent_add, sndExponent_add, map_add, map_add]
    exact ⟨add_le_add q₁.1 q₂.1, add_le_add q₁.2 q₂.2⟩
  · intro e he
    let e₁ : (σ ⊕ σ') →₀ ℕ := Finsupp.sumFinsuppEquivProdFinsupp.symm (a₁, b₁)
    let e₂ : (σ ⊕ σ') →₀ ℕ := Finsupp.sumFinsuppEquivProdFinsupp.symm (a₂, b₂)
    have ha₁ : fstExponent e₁ = a₁ := by simp [fstExponent, e₁]
    have hb₁ : sndExponent e₁ = b₁ := by simp [sndExponent, e₁]
    have ha₂ : fstExponent e₂ = a₂ := by simp [fstExponent, e₂]
    have hb₂ : sndExponent e₂ = b₂ := by simp [sndExponent, e₂]
    have iff₁ : ∀ x, x = e₁ ↔ fstExponent x = a₁ ∧ sndExponent x = b₁ := fun x =>
      ⟨by rintro rfl; exact ⟨ha₁, hb₁⟩, fun h => eq_of_fstExponent_eq_of_sndExponent_eq (h.1.trans ha₁.symm) (h.2.trans hb₁.symm)⟩
    have iff₂ : ∀ x, x = e₂ ↔ fstExponent x = a₂ ∧ sndExponent x = b₂ := fun x =>
      ⟨by rintro rfl; exact ⟨ha₂, hb₂⟩, fun h => eq_of_fstExponent_eq_of_sndExponent_eq (h.1.trans ha₂.symm) (h.2.trans hb₂.symm)⟩
    have key : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal e, coeff p.1 H₁ * coeff p.2 H₂ =
        coeff p.1 (monomial e₁ (1 : K)) * coeff p.2 (monomial e₂ (1 : K)) := by
      intro p hp
      have hpe := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      have hsum : fstExponent p.1 + fstExponent p.2 = a₁ + a₂ := by rw [← fstExponent_add, hpe, he]
      rw [coeff_monomial, coeff_monomial]
      by_cases h : fstExponent p.1 = a₁
      · have h' : fstExponent p.2 = a₂ := by rw [h] at hsum; exact add_left_cancel hsum
        rw [h₁.2 _ h, h₂.2 _ h']
        simp only [iff₁, iff₂, h, h', true_and]
      · have hn₁ : p.1 ≠ e₁ := fun h0 => h ((iff₁ _).mp h0).1
        by_cases hle : a₁ ≤ fstExponent p.1
        · have hn : ¬ a₂ ≤ fstExponent p.2 := by
            intro h2
            apply h
            apply le_antisymm _ hle
            have : fstExponent p.1 + a₂ ≤ a₁ + a₂ := by rw [← hsum]; exact add_le_add le_rfl h2
            exact le_of_add_le_add_right this
          have hz : coeff p.2 H₂ = 0 := by
            by_contra hz; exact hn (h₂.1 _ hz).1
          have hn₂ : p.2 ≠ e₂ := fun h0 => hn (((iff₂ _).mp h0).1 ▸ le_rfl)
          simp [hz, hn₂]
        · have hz : coeff p.1 H₁ = 0 := by
            by_contra hz; exact hle (h₁.1 _ hz).1
          simp [hz, hn₁]
    rw [coeff_mul, Finset.sum_congr rfl key, ← coeff_mul, monomial_mul_monomial, one_mul, coeff_monomial]
    by_cases hb : sndExponent e = b₁ + b₂
    · have : e = e₁ + e₂ := eq_of_fstExponent_eq_of_sndExponent_eq (by rw [fstExponent_add, ha₁, ha₂, he]) (by rw [sndExponent_add, hb₁, hb₂, hb])
      simp [this, sndExponent_add, hb₁, hb₂]
    · have : e ≠ e₁ + e₂ := by
        rintro rfl; apply hb; rw [sndExponent_add, hb₁, hb₂]
      simp [this, hb]

theorem HasLeadingMonomial.pow {H : MvPowerSeries (σ ⊕ σ') K} {a : σ →₀ ℕ} {b : σ' →₀ ℕ} (h : HasLeadingMonomial H a b) (m : ℕ) :
    HasLeadingMonomial (H ^ m) (m • a) (m • b) := by
  induction m with
  | zero => simpa using (triangular_one (K := K))
  | succ m ih => rw [pow_succ, succ_nsmul, succ_nsmul]; exact ih.mul h
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.DerivativeIdeals
