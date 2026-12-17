import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CoeffLinearExtension
open MvPowerSeries Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.InverseSubstitution

section
variable {K : Type*} [CommRing K] {σ : Type*}

def CoeffsVanishBelow (n : ℕ) (A : MvPowerSeries σ K) : Prop := ∀ d : σ →₀ ℕ, d.degree < n → coeff d A = 0

theorem coeffsVanishBelow_add {n : ℕ} {A B : MvPowerSeries σ K} (hA : CoeffsVanishBelow n A) (hB : CoeffsVanishBelow n B) : CoeffsVanishBelow n (A + B) :=
  fun d hd => by rw [map_add, hA d hd, hB d hd, add_zero]

theorem coeffsVanishBelow_mono {m n : ℕ} {A : MvPowerSeries σ K} (h : CoeffsVanishBelow n A) (hmn : m ≤ n) : CoeffsVanishBelow m A :=
  fun d hd => h d (lt_of_lt_of_le hd hmn)

theorem coeffsVanishBelow_zero_degree (A : MvPowerSeries σ K) : CoeffsVanishBelow 0 A := fun _ hd => absurd hd (Nat.not_lt_zero _)

theorem coeffsVanishBelow_zero (n : ℕ) : CoeffsVanishBelow n (0 : MvPowerSeries σ K) := fun _ _ => map_zero _

theorem coeffsVanishBelow_mul {m n : ℕ} {A B : MvPowerSeries σ K} (hA : CoeffsVanishBelow m A) (hB : CoeffsVanishBelow n B) :
    CoeffsVanishBelow (m + n) (A * B) := by
  intro d hd
  classical
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have : p.1.degree + p.2.degree = d.degree := by rw [← map_add, hp]
  by_cases h1 : p.1.degree < m
  · rw [hA _ h1, zero_mul]
  · rw [hB _ (by omega), mul_zero]

theorem coeffsVanishBelow_pow {m : ℕ} {A : MvPowerSeries σ K} (hA : CoeffsVanishBelow m A) : ∀ b : ℕ, CoeffsVanishBelow (m * b) (A ^ b)
  | 0 => by simpa using coeffsVanishBelow_zero_degree (1 : MvPowerSeries σ K)
  | b + 1 => by rw [pow_succ, Nat.mul_succ]; exact coeffsVanishBelow_mul (coeffsVanishBelow_pow hA b) hA

theorem coeffsVanishBelow_prod {ι : Type*} (s : Finset ι) (n : ι → ℕ) (A : ι → MvPowerSeries σ K)
    (h : ∀ i ∈ s, CoeffsVanishBelow (n i) (A i)) : CoeffsVanishBelow (∑ i ∈ s, n i) (∏ i ∈ s, A i) := by
  classical
  revert h
  refine Finset.induction_on s (fun _ => by simpa using coeffsVanishBelow_zero_degree (1 : MvPowerSeries σ K)) ?_
  intro j s hj ih h
  rw [Finset.sum_insert hj, Finset.prod_insert hj]
  exact coeffsVanishBelow_mul (h j (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem coeffsVanishBelow_mul_sub_mul {m n : ℕ} {A A' B B' : MvPowerSeries σ K} (hA' : CoeffsVanishBelow m A') (hB : CoeffsVanishBelow n B)
    (hdA : CoeffsVanishBelow (m + 1) (A - A')) (hdB : CoeffsVanishBelow (n + 1) (B - B')) : CoeffsVanishBelow (m + n + 1) (A * B - A' * B') := by
  have : A * B - A' * B' = (A - A') * B + A' * (B - B') := by ring
  rw [this]
  exact coeffsVanishBelow_add (coeffsVanishBelow_mono (coeffsVanishBelow_mul hdA hB) (by omega)) (coeffsVanishBelow_mono (coeffsVanishBelow_mul hA' hdB) (by omega))

theorem coeffsVanishBelow_one_of_constantCoeff_eq_zero {A : MvPowerSeries σ K} (h : constantCoeff A = 0) : CoeffsVanishBelow 1 A := by
  intro d hd
  have : d = 0 := (Finsupp.degree_eq_zero_iff d).1 (by omega)
  rw [this, coeff_zero_eq_constantCoeff_apply, h]

theorem constantCoeff_eq_zero_of_coeffsVanishBelow_one {A : MvPowerSeries σ K} (h : CoeffsVanishBelow 1 A) : constantCoeff A = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]; exact h 0 (by simp)

theorem coeffsVanishBelow_pow_sub_pow {A A' : MvPowerSeries σ K} (hA : CoeffsVanishBelow 1 A) (hA' : CoeffsVanishBelow 1 A') (h2 : CoeffsVanishBelow 2 (A - A')) :
    ∀ b : ℕ, CoeffsVanishBelow (b + 1) (A ^ b - A' ^ b)
  | 0 => by simpa using coeffsVanishBelow_zero (K := K) (σ := σ) 1
  | b + 1 => by
    rw [pow_succ, pow_succ]
    exact coeffsVanishBelow_mul_sub_mul (by simpa using coeffsVanishBelow_pow hA' b) hA (coeffsVanishBelow_pow_sub_pow hA hA' h2 b) h2

theorem coeffsVanishBelow_prod_sub_prod {ι : Type*} (s : Finset ι) (n : ι → ℕ) (A A' : ι → MvPowerSeries σ K)
    (hA : ∀ i ∈ s, CoeffsVanishBelow (n i) (A i)) (hA' : ∀ i ∈ s, CoeffsVanishBelow (n i) (A' i))
    (hd : ∀ i ∈ s, CoeffsVanishBelow (n i + 1) (A i - A' i)) :
    CoeffsVanishBelow (∑ i ∈ s, n i + 1) (∏ i ∈ s, A i - ∏ i ∈ s, A' i) := by
  classical
  revert hA hA' hd
  refine Finset.induction_on s (fun _ _ _ => by simpa using coeffsVanishBelow_zero (K := K) (σ := σ) 1) ?_
  intro j s hj ih hA hA' hd
  rw [Finset.sum_insert hj, Finset.prod_insert hj, Finset.prod_insert hj]
  have := coeffsVanishBelow_mul_sub_mul (hA' j (Finset.mem_insert_self _ _))
    (coeffsVanishBelow_prod s n A fun i hi => hA i (Finset.mem_insert_of_mem hi)) (hd j (Finset.mem_insert_self _ _))
    (ih (fun i hi => hA i (Finset.mem_insert_of_mem hi)) (fun i hi => hA' i (Finset.mem_insert_of_mem hi))
      (fun i hi => hd i (Finset.mem_insert_of_mem hi)))
  exact coeffsVanishBelow_mono this (by omega)

theorem coeffsVanishBelow_degree_prod_pow {τ : Type*} (a : τ → MvPowerSeries σ K) (ha : ∀ s, constantCoeff (a s) = 0) (e : τ →₀ ℕ) :
    CoeffsVanishBelow e.degree (e.prod fun s n => a s ^ n) := by
  rw [Finsupp.degree_apply]
  refine coeffsVanishBelow_prod _ _ _ fun s _ => ?_
  simpa using coeffsVanishBelow_pow (coeffsVanishBelow_one_of_constantCoeff_eq_zero (ha s)) (e s)

theorem coeffsVanishBelow_one_X (i : σ) : CoeffsVanishBelow 1 (X i : MvPowerSeries σ K) := coeffsVanishBelow_one_of_constantCoeff_eq_zero (by simp)

theorem coeffsVanishBelow_prod_pow_sub_prod_X_pow (h : σ → MvPowerSeries σ K) (hh : ∀ i, CoeffsVanishBelow 2 (h i - X i)) (e : σ →₀ ℕ) :
    CoeffsVanishBelow (e.degree + 1) ((e.prod fun s n => h s ^ n) - e.prod fun s n => (X s : MvPowerSeries σ K) ^ n) := by
  have h1 : ∀ i, CoeffsVanishBelow 1 (h i) := fun i => by
    have := coeffsVanishBelow_add (coeffsVanishBelow_mono (hh i) (by omega)) (coeffsVanishBelow_one_X (K := K) i)
    simpa using this
  rw [Finsupp.degree_apply]
  refine coeffsVanishBelow_prod_sub_prod _ _ _ _ (fun s _ => by simpa using coeffsVanishBelow_pow (h1 s) (e s))
    (fun s _ => by simpa using coeffsVanishBelow_pow (coeffsVanishBelow_one_X (K := K) s) (e s)) (fun s _ => coeffsVanishBelow_pow_sub_pow (h1 s) (coeffsVanishBelow_one_X s) (hh s) _)

theorem coeff_prod_pow_eq_ite_of_degree_le [DecidableEq σ] (h : σ → MvPowerSeries σ K) (hh : ∀ i, CoeffsVanishBelow 2 (h i - X i)) (e d : σ →₀ ℕ)
    (hd : d.degree ≤ e.degree) : coeff d (e.prod fun s n => h s ^ n) = if d = e then 1 else 0 := by
  have := coeffsVanishBelow_prod_pow_sub_prod_X_pow h hh e d (by omega)
  rw [map_sub, sub_eq_zero] at this
  rw [this, ← monomial_one_eq, coeff_monomial]

theorem exists_eq_single_of_degree_eq_one {d : σ →₀ ℕ} (hd : d.degree = 1) : ∃ j, d = Finsupp.single j 1 := by
  classical
  have hne : d ≠ 0 := by rintro rfl; simp at hd
  obtain ⟨j, hj⟩ : ∃ j, d j ≠ 0 := by
    by_contra hc; exact hne (Finsupp.ext fun i => by by_contra h'; exact hc ⟨i, h'⟩)
  have hle : Finsupp.single j 1 ≤ d := by rw [Finsupp.single_le_iff]; omega
  refine ⟨j, ?_⟩
  have h2 : (d - Finsupp.single j 1).degree = 0 := by
    have := congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
    rw [map_add, Finsupp.degree_single, hd] at this; omega
  rw [Finsupp.degree_eq_zero_iff, tsub_eq_zero_iff_le] at h2
  exact le_antisymm h2 hle
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.InverseSubstitution
