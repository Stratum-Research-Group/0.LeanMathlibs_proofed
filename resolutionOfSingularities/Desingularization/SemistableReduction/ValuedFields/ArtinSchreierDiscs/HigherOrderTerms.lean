import Mathlib
open MvPowerSeries

namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.HigherOrderTerms

section
variable {R : Type*} [CommRing R] {σ : Type*}

def higherOrderTerms (n : ℕ) (f : MvPowerSeries σ R) : Prop := ∀ I : σ →₀ ℕ, I.degree < n → coeff I f = 0

lemma isHigherOrder_iff (n : ℕ) (f : MvPowerSeries σ R) : higherOrderTerms n f ↔ (n : ℕ∞) ≤ f.order := by
  constructor
  · intro h; exact nat_le_order h
  · intro h I hI; exact coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast hI) h)

lemma isHigherOrder_zero_left (f : MvPowerSeries σ R) : higherOrderTerms 0 f := fun I h => absurd h (Nat.not_lt_zero _)

lemma isHigherOrder_zero (n : ℕ) : higherOrderTerms n (0 : MvPowerSeries σ R) := fun I _ => by simp

lemma isHigherOrder_add {n : ℕ} {f g : MvPowerSeries σ R} (hf : higherOrderTerms n f) (hg : higherOrderTerms n g) : higherOrderTerms n (f + g) :=
  fun I h => by simp [hf I h, hg I h]

lemma isHigherOrder_sub {n : ℕ} {f g : MvPowerSeries σ R} (hf : higherOrderTerms n f) (hg : higherOrderTerms n g) : higherOrderTerms n (f - g) :=
  fun I h => by simp [hf I h, hg I h]

lemma isHigherOrder_mono {m n : ℕ} (hmn : m ≤ n) {f : MvPowerSeries σ R} (hf : higherOrderTerms n f) : higherOrderTerms m f :=
  fun I h => hf I (lt_of_lt_of_le h hmn)

lemma isHigherOrder_smul {n : ℕ} (c : R) {f : MvPowerSeries σ R} (hf : higherOrderTerms n f) : higherOrderTerms n (c • f) :=
  fun I h => by simp [hf I h]

lemma isHigherOrder_mul {m n : ℕ} {f g : MvPowerSeries σ R} (hf : higherOrderTerms m f) (hg : higherOrderTerms n g) :
    higherOrderTerms (m + n) (f * g) := by
  rw [isHigherOrder_iff] at *
  calc ((m + n : ℕ) : ℕ∞) = (m : ℕ∞) + n := by push_cast; rfl
    _ ≤ f.order + g.order := add_le_add hf hg
    _ ≤ (f * g).order := le_order_mul

lemma isHigherOrder_mul_left {n : ℕ} (f : MvPowerSeries σ R) {g : MvPowerSeries σ R} (hg : higherOrderTerms n g) :
    higherOrderTerms n (f * g) := by
  simpa using isHigherOrder_mul (isHigherOrder_zero_left f) hg

lemma isHigherOrder_mul_right {n : ℕ} {f : MvPowerSeries σ R} (hf : higherOrderTerms n f) (g : MvPowerSeries σ R) :
    higherOrderTerms n (f * g) := by
  rw [mul_comm]; exact isHigherOrder_mul_left g hf

lemma isHigherOrder_pow {f : MvPowerSeries σ R} (hf : higherOrderTerms 1 f) (n : ℕ) : higherOrderTerms n (f ^ n) := by
  induction n with
  | zero => exact isHigherOrder_zero_left _
  | succ n ih => rw [pow_succ]; exact isHigherOrder_mul ih hf

lemma isHigherOrder_sum {ι : Type*} (s : Finset ι) {n : ℕ} (f : ι → MvPowerSeries σ R)
    (h : ∀ i ∈ s, higherOrderTerms n (f i)) : higherOrderTerms n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isHigherOrder_zero n
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isHigherOrder_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma eq_zero_of_isHigherOrder {f : MvPowerSeries σ R} (h : ∀ n, higherOrderTerms n f) : f = 0 := by
  ext I; simpa using h (I.degree + 1) I (Nat.lt_succ_self _)

lemma isHigherOrder_one_iff (f : MvPowerSeries σ R) : higherOrderTerms 1 f ↔ constantCoeff f = 0 := by
  constructor
  · intro h; rw [← coeff_zero_eq_constantCoeff_apply]; exact h 0 (by simp)
  · intro h I hI
    have : I = 0 := (Finsupp.degree_eq_zero_iff I).mp (by omega)
    subst this; rw [coeff_zero_eq_constantCoeff_apply]; exact h

lemma isHigherOrder_X (k : σ) : higherOrderTerms 1 (X k : MvPowerSeries σ R) := by
  rw [isHigherOrder_one_iff]; simp

lemma hasSubst_of_isHigherOrder [Finite σ] {τ : Type*} {a : σ → MvPowerSeries τ R} (ha : ∀ k, higherOrderTerms 1 (a k)) :
    HasSubst a :=
  hasSubst_of_constantCoeff_zero fun k => (isHigherOrder_one_iff _).mp (ha k)

end

section
variable {R : Type*} [CommRing R] {σ : Type*} [DecidableEq σ]

lemma exists_split_of_le (s : Finset σ) : ∀ f : MvPowerSeries σ R,
    (∀ I : σ →₀ ℕ, (∀ l ∈ s, I l = 0) → coeff I f = 0) →
    ∃ g : σ → MvPowerSeries σ R, f = ∑ k ∈ s, X k * g k := by
  induction s using Finset.induction_on with
  | empty =>
    intro f hf
    refine ⟨0, ?_⟩
    ext I; simpa using hf I (by simp)
  | insert a s ha ih =>
    intro f hf
    let r : MvPowerSeries σ R := fun I => if I a = 0 then coeff I f else 0
    have hr : ∀ I, coeff I r = if I a = 0 then coeff I f else 0 := fun I => rfl
    have hdvd : (X a : MvPowerSeries σ R) ∣ f - r := by
      rw [X_dvd_iff]; intro m hm; simp [hr, hm]
    obtain ⟨ga, hga⟩ := hdvd
    obtain ⟨g, hg⟩ := ih r (by
      intro I hI
      rw [hr]; split_ifs with h0
      · exact hf I (by
          intro l hl; rcases Finset.mem_insert.mp hl with rfl | hl
          · exact h0
          · exact hI l hl)
      · rfl)
    refine ⟨Function.update g a ga, ?_⟩
    rw [Finset.sum_insert ha, Function.update_self]
    have : ∑ k ∈ s, X k * Function.update g a ga k = ∑ k ∈ s, X k * g k :=
      Finset.sum_congr rfl fun k hk => by
        rw [Function.update_of_ne (by rintro rfl; exact ha hk)]
    rw [this, ← hg, ← hga]; ring

variable [Fintype σ]

lemma exists_split (f : MvPowerSeries σ R) :
    ∃ g : σ → MvPowerSeries σ R, f = C (constantCoeff f) + ∑ k, X k * g k := by
  obtain ⟨g, hg⟩ := exists_split_of_le (Finset.univ : Finset σ) (f - C (constantCoeff f)) (by
    intro I hI
    have : I = 0 := by ext l; simpa using hI l (Finset.mem_univ l)
    subst this
    simp [coeff_zero_eq_constantCoeff_apply])
  exact ⟨g, by rw [← hg]; ring⟩

theorem deriv_ext {τ : Type*} (Φ : MvPowerSeries σ R →ₐ[R] MvPowerSeries τ R)
    (hΦ : ∀ k, higherOrderTerms 1 (Φ (X k))) (E : MvPowerSeries σ R →ₗ[R] MvPowerSeries τ R)
    (hE : ∀ f g, E (f * g) = Φ f * E g + Φ g * E f) (hX : ∀ k, E (X k) = 0) :
    ∀ f, E f = 0 := by
  have h1 : E 1 = 0 := by
    have := hE 1 1; simp only [mul_one, map_one, one_mul] at this
    simpa using this
  have hC : ∀ c : R, E (C c) = 0 := by
    intro c
    have : (C c : MvPowerSeries σ R) = c • (1 : MvPowerSeries σ R) := by
      rw [smul_eq_C_mul, mul_one]
    rw [this, map_smul, h1, smul_zero]
  have key : ∀ n f, higherOrderTerms n (E f) := by
    intro n
    induction n with
    | zero => intro f; exact isHigherOrder_zero_left _
    | succ n ih =>
      intro f
      obtain ⟨g, hg⟩ := exists_split f
      rw [hg, map_add, hC, zero_add, map_sum]
      apply isHigherOrder_sum
      intro k _
      rw [hE, hX, mul_zero, add_zero, Nat.add_comm]
      exact isHigherOrder_mul (hΦ k) (ih (g k))
  intro f
  exact eq_zero_of_isHigherOrder fun n => key n f

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.HigherOrderTerms
