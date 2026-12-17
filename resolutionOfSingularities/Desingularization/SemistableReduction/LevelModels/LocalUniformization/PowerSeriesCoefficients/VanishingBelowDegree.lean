import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.LinearExtensionDeformation
open MvPowerSeries Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.VanishesBelowDegree

section
variable {K : Type*} [CommRing K] {σ : Type*}

def VanishesBelowDegree (n : ℕ) (A : MvPowerSeries σ K) : Prop := ∀ d : σ →₀ ℕ, d.degree < n → coeff d A = 0

theorem vanishesBelowDegree_add {n : ℕ} {A B : MvPowerSeries σ K} (hA : VanishesBelowDegree n A) (hB : VanishesBelowDegree n B) : VanishesBelowDegree n (A + B) :=
  fun d hd => by rw [map_add, hA d hd, hB d hd, add_zero]

theorem vanishesBelowDegree_mono {m n : ℕ} {A : MvPowerSeries σ K} (h : VanishesBelowDegree n A) (hmn : m ≤ n) : VanishesBelowDegree m A :=
  fun d hd => h d (lt_of_lt_of_le hd hmn)

theorem vanishesBelowDegree_zero (A : MvPowerSeries σ K) : VanishesBelowDegree 0 A := fun _ hd => absurd hd (Nat.not_lt_zero _)

theorem zero_vanishesBelowDegree (n : ℕ) : VanishesBelowDegree n (0 : MvPowerSeries σ K) := fun _ _ => map_zero _

theorem vanishesBelowDegree_mul {m n : ℕ} {A B : MvPowerSeries σ K} (hA : VanishesBelowDegree m A) (hB : VanishesBelowDegree n B) :
    VanishesBelowDegree (m + n) (A * B) := by
  intro d hd
  classical
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have : p.1.degree + p.2.degree = d.degree := by rw [← map_add, hp]
  by_cases h1 : p.1.degree < m
  · rw [hA _ h1, zero_mul]
  · rw [hB _ (by omega), mul_zero]

theorem vanishesBelowDegree_pow {m : ℕ} {A : MvPowerSeries σ K} (hA : VanishesBelowDegree m A) : ∀ b : ℕ, VanishesBelowDegree (m * b) (A ^ b)
  | 0 => by simpa using vanishesBelowDegree_zero (1 : MvPowerSeries σ K)
  | b + 1 => by rw [pow_succ, Nat.mul_succ]; exact vanishesBelowDegree_mul (vanishesBelowDegree_pow hA b) hA

theorem vanishesBelowDegree_prod {ι : Type*} (s : Finset ι) (n : ι → ℕ) (A : ι → MvPowerSeries σ K)
    (h : ∀ i ∈ s, VanishesBelowDegree (n i) (A i)) : VanishesBelowDegree (∑ i ∈ s, n i) (∏ i ∈ s, A i) := by
  classical
  revert h
  refine Finset.induction_on s (fun _ => by simpa using vanishesBelowDegree_zero (1 : MvPowerSeries σ K)) ?_
  intro j s hj ih h
  rw [Finset.sum_insert hj, Finset.prod_insert hj]
  exact vanishesBelowDegree_mul (h j (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem vanishesBelowDegree_mul_sub_mul {m n : ℕ} {A A' B B' : MvPowerSeries σ K} (hA' : VanishesBelowDegree m A') (hB : VanishesBelowDegree n B)
    (hdA : VanishesBelowDegree (m + 1) (A - A')) (hdB : VanishesBelowDegree (n + 1) (B - B')) : VanishesBelowDegree (m + n + 1) (A * B - A' * B') := by
  have : A * B - A' * B' = (A - A') * B + A' * (B - B') := by ring
  rw [this]
  exact vanishesBelowDegree_add (vanishesBelowDegree_mono (vanishesBelowDegree_mul hdA hB) (by omega)) (vanishesBelowDegree_mono (vanishesBelowDegree_mul hA' hdB) (by omega))

theorem vanishesBelowDegree_one_of_constantCoeff_eq_zero {A : MvPowerSeries σ K} (h : constantCoeff A = 0) : VanishesBelowDegree 1 A := by
  intro d hd
  have : d = 0 := (Finsupp.degree_eq_zero_iff d).1 (by omega)
  rw [this, coeff_zero_eq_constantCoeff_apply, h]

theorem constantCoeff_eq_zero_of_vanishesBelowDegree_one {A : MvPowerSeries σ K} (h : VanishesBelowDegree 1 A) : constantCoeff A = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]; exact h 0 (by simp)

theorem vanishesBelowDegree_pow_sub_pow {A A' : MvPowerSeries σ K} (hA : VanishesBelowDegree 1 A) (hA' : VanishesBelowDegree 1 A') (h2 : VanishesBelowDegree 2 (A - A')) :
    ∀ b : ℕ, VanishesBelowDegree (b + 1) (A ^ b - A' ^ b)
  | 0 => by simpa using zero_vanishesBelowDegree (K := K) (σ := σ) 1
  | b + 1 => by
    rw [pow_succ, pow_succ]
    exact vanishesBelowDegree_mul_sub_mul (by simpa using vanishesBelowDegree_pow hA' b) hA (vanishesBelowDegree_pow_sub_pow hA hA' h2 b) h2

theorem vanishesBelowDegree_prod_sub_prod {ι : Type*} (s : Finset ι) (n : ι → ℕ) (A A' : ι → MvPowerSeries σ K)
    (hA : ∀ i ∈ s, VanishesBelowDegree (n i) (A i)) (hA' : ∀ i ∈ s, VanishesBelowDegree (n i) (A' i))
    (hd : ∀ i ∈ s, VanishesBelowDegree (n i + 1) (A i - A' i)) :
    VanishesBelowDegree (∑ i ∈ s, n i + 1) (∏ i ∈ s, A i - ∏ i ∈ s, A' i) := by
  classical
  revert hA hA' hd
  refine Finset.induction_on s (fun _ _ _ => by simpa using zero_vanishesBelowDegree (K := K) (σ := σ) 1) ?_
  intro j s hj ih hA hA' hd
  rw [Finset.sum_insert hj, Finset.prod_insert hj, Finset.prod_insert hj]
  have := vanishesBelowDegree_mul_sub_mul (hA' j (Finset.mem_insert_self _ _))
    (vanishesBelowDegree_prod s n A fun i hi => hA i (Finset.mem_insert_of_mem hi)) (hd j (Finset.mem_insert_self _ _))
    (ih (fun i hi => hA i (Finset.mem_insert_of_mem hi)) (fun i hi => hA' i (Finset.mem_insert_of_mem hi))
      (fun i hi => hd i (Finset.mem_insert_of_mem hi)))
  exact vanishesBelowDegree_mono this (by omega)

theorem vanishesBelowDegree_finsuppProd_pow {τ : Type*} (a : τ → MvPowerSeries σ K) (ha : ∀ s, constantCoeff (a s) = 0) (e : τ →₀ ℕ) :
    VanishesBelowDegree e.degree (e.prod fun s n => a s ^ n) := by
  rw [Finsupp.degree_apply]
  refine vanishesBelowDegree_prod _ _ _ fun s _ => ?_
  simpa using vanishesBelowDegree_pow (vanishesBelowDegree_one_of_constantCoeff_eq_zero (ha s)) (e s)

theorem vanishesBelowDegree_one_X (i : σ) : VanishesBelowDegree 1 (X i : MvPowerSeries σ K) := vanishesBelowDegree_one_of_constantCoeff_eq_zero (by simp)

theorem vanishesBelowDegree_finsuppProd_pow_sub_X (h : σ → MvPowerSeries σ K) (hh : ∀ i, VanishesBelowDegree 2 (h i - X i)) (e : σ →₀ ℕ) :
    VanishesBelowDegree (e.degree + 1) ((e.prod fun s n => h s ^ n) - e.prod fun s n => (X s : MvPowerSeries σ K) ^ n) := by
  have h1 : ∀ i, VanishesBelowDegree 1 (h i) := fun i => by
    have := vanishesBelowDegree_add (vanishesBelowDegree_mono (hh i) (by omega)) (vanishesBelowDegree_one_X (K := K) i)
    simpa using this
  rw [Finsupp.degree_apply]
  refine vanishesBelowDegree_prod_sub_prod _ _ _ _ (fun s _ => by simpa using vanishesBelowDegree_pow (h1 s) (e s))
    (fun s _ => by simpa using vanishesBelowDegree_pow (vanishesBelowDegree_one_X (K := K) s) (e s)) (fun s _ => vanishesBelowDegree_pow_sub_pow (h1 s) (vanishesBelowDegree_one_X s) (hh s) _)

theorem coeff_finsuppProd_pow_of_degree_le [DecidableEq σ] (h : σ → MvPowerSeries σ K) (hh : ∀ i, VanishesBelowDegree 2 (h i - X i)) (e d : σ →₀ ℕ)
    (hd : d.degree ≤ e.degree) : coeff d (e.prod fun s n => h s ^ n) = if d = e then 1 else 0 := by
  have := vanishesBelowDegree_finsuppProd_pow_sub_X h hh e d (by omega)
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
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.VanishesBelowDegree
