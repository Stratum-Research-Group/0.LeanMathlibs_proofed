import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.WeightedContraction
open MvPowerSeries

namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.HigherOrderTerms

section
variable {O : Type*} [CommRing O] {A : Type*} [CommRing A] [Algebra O A] (v : Derivation O A A)

lemma iterate_subst_linearPart (k : ℕ) (y : A) : (⇑v)^[k] y = ((v : A →ₗ[O] A) ^ k) y := by
  rw [Module.End.pow_apply]; rfl

lemma iterate_succ_apply (k : ℕ) (y : A) : (⇑v)^[k + 1] y = v ((⇑v)^[k] y) :=
  Function.iterate_succ_apply' _ _ _

lemma iterate_pow (x : A) (m : ℕ) : ∀ k, k ≤ m → ∃ s : A,
    (⇑v)^[k] (x ^ m) = x ^ (m - k) * ((m.descFactorial k : A) * v x ^ k + x * s) := by
  intro k
  induction k with
  | zero => intro _; exact ⟨0, by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨s, hs⟩ := ih (by omega)
    obtain ⟨n, hn⟩ : ∃ n, m - k = n + 1 := ⟨m - k - 1, by omega⟩
    refine ⟨v ((m.descFactorial k : A) * v x ^ k + x * s) + ((n + 1 : ℕ) : A) * v x * s, ?_⟩
    rw [iterate_succ_apply, hs, hn, show m - (k + 1) = n by omega, Derivation.leibniz,
      Derivation.leibniz_pow, Nat.descFactorial_succ, hn]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    push_cast
    ring

lemma iterate_mul_pow (g h : A) (hg : v g = 0) (hh : v h = 1) (k : ℕ) :
    ∀ j, j ≤ k → (⇑v)^[j] (g * h ^ k) = (k.descFactorial j : A) * (g * h ^ (k - j)) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    rw [iterate_succ_apply, ih (by omega)]
    obtain ⟨n, hn⟩ : ∃ n, k - j = n + 1 := ⟨k - j - 1, by omega⟩
    rw [hn, show k - (j + 1) = n by omega, Nat.descFactorial_succ, hn]
    rw [Derivation.leibniz, Derivation.leibniz, Derivation.leibniz_pow, hg, hh]
    simp only [smul_eq_mul, nsmul_eq_mul, Derivation.map_natCast, Nat.add_sub_cancel]
    push_cast
    ring

variable (p : ℕ) [hp : Fact p.Prime] [CharP O p]

lemma decomposition_induction (h : A) (hh : v h = 1) : ∀ k, k ≤ p → ∀ f : A, (⇑v)^[k] f = 0 →
    ∃ c : ℕ → A, (∀ a, v (c a) = 0) ∧ f = ∑ a ∈ Finset.range k, c a * h ^ a := by
  intro k
  induction k with
  | zero => intro _ f hf; exact ⟨0, by simp, by simpa using hf⟩
  | succ k ih =>
    intro hk f hf
    have hu : IsUnit (k.factorial : O) :=
      isUnit_natCast p _ (by rw [hp.out.dvd_factorial]; omega)
    obtain ⟨g, hgdef⟩ : ∃ g, g = (⇑v)^[k] f := ⟨_, rfl⟩
    have hg : v g = 0 := by rw [hgdef, ← iterate_succ_apply]; exact hf
    obtain ⟨ki, hki⟩ : ∃ ki : O, ki * (k.factorial : O) = 1 := ⟨_, hu.val_inv_mul⟩
    have hf' : (⇑v)^[k] (f - ki • (g * h ^ k)) = 0 := by
      rw [iterate_subst_linearPart, map_sub, map_smul, ← iterate_subst_linearPart, ← iterate_subst_linearPart, iterate_mul_pow v g h hg hh k k le_rfl,
        Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one, ← hgdef,
        show ((k.factorial : ℕ) : A) * g = ((k.factorial : O)) • g by
          rw [Algebra.smul_def, map_natCast],
        smul_smul, hki, one_smul, sub_self]
    obtain ⟨c, hc, hcf⟩ := ih (by omega) _ hf'
    refine ⟨Function.update c k (ki • g), fun a => ?_, ?_⟩
    · by_cases ha : a = k
      · subst ha; rw [Function.update_self, v.map_smul, hg, smul_zero]
      · rw [Function.update_of_ne ha]; exact hc a
    · rw [Finset.sum_range_succ, Function.update_self]
      have : ∑ a ∈ Finset.range k, Function.update c k (ki • g) a * h ^ a =
          ∑ a ∈ Finset.range k, c a * h ^ a :=
        Finset.sum_congr rfl fun a ha => by
          rw [Function.update_of_ne (by have := Finset.mem_range.mp ha; omega)]
      rw [this, ← hcf, smul_mul_assoc]; abel

theorem exists_decomposition (h : A) (hh : v h = 1) (hnil : ∀ f, (⇑v)^[p] f = 0) (f : A) :
    ∃ c : Fin p → A, (∀ a, v (c a) = 0) ∧ f = ∑ a, c a * h ^ (a : ℕ) := by
  obtain ⟨c, hc, hcf⟩ := decomposition_induction v p h hh p le_rfl f (hnil f)
  refine ⟨fun a => c a, fun a => hc a, ?_⟩
  rw [hcf, Fin.sum_univ_eq_sum_range (fun a => c a * h ^ a) p]

end

section
variable {O : Type*} [CommRing O] (p : ℕ) [hp : Fact p.Prime] [CharP O p]
  {σ : Type*} [Fintype σ] [DecidableEq σ]
  (v : Derivation O (MvPowerSeries σ O) (MvPowerSeries σ O)) (i : σ)

theorem exists_homogeneousSlice (hnil : ∀ f, (⇑v)^[p] f = 0) (hu : IsUnit (v (X i))) :
    ∃ q : MvPowerSeries σ O, v (X i * q) = 1 := by
  have hp2 : 2 ≤ p := hp.out.two_le
  obtain ⟨s1, hs1⟩ := iterate_pow v (X i : MvPowerSeries σ O) (p - 1) (p - 1) le_rfl
  obtain ⟨s2, hs2⟩ := iterate_pow v (X i : MvPowerSeries σ O) (p - 1) (p - 2) (by omega)
  set a := (⇑v)^[p - 1] ((X i : MvPowerSeries σ O) ^ (p - 1)) with ha_def
  set b := (⇑v)^[p - 2] ((X i : MvPowerSeries σ O) ^ (p - 1)) with hb_def
  have hva : v a = 0 := by
    rw [ha_def, ← iterate_succ_apply, show p - 1 + 1 = p by omega, hnil]
  have hvb : v b = a := by
    rw [hb_def, ← iterate_succ_apply, show p - 2 + 1 = p - 1 by omega]
  have hau : IsUnit a := by
    rw [isUnit_iff_constantCoeff, hs1]
    simp only [Nat.sub_self, pow_zero, one_mul, Nat.descFactorial_self, map_add, map_mul,
      map_natCast, map_pow, constantCoeff_X, zero_mul, add_zero]
    exact (isUnit_natCast p _ (by rw [hp.out.dvd_factorial]; omega)).mul
      ((hu.map constantCoeff).pow _)
  obtain ⟨ai, hai⟩ : ∃ ai, a * ai = 1 := ⟨_, hau.mul_val_inv⟩
  have hvai : v ai = 0 := by
    have h1 := congrArg v hai
    rw [Derivation.leibniz, hva, smul_zero, add_zero, Derivation.map_one_eq_zero, smul_eq_mul] at h1
    calc v ai = ai * (a * v ai) := by rw [← mul_assoc, mul_comm ai a, hai, one_mul]
      _ = 0 := by rw [h1, mul_zero]
  refine ⟨((((p - 1).descFactorial (p - 2) : ℕ) : MvPowerSeries σ O) * v (X i) ^ (p - 2) +
    X i * s2) * ai, ?_⟩
  have hb : b = X i * ((((p - 1).descFactorial (p - 2) : ℕ) : MvPowerSeries σ O) *
      v (X i) ^ (p - 2) + X i * s2) := by
    rw [hs2, show p - 1 - (p - 2) = 1 by omega, pow_one]
  rw [← mul_assoc, ← hb, Derivation.leibniz, hvai, smul_zero, zero_add, hvb, smul_eq_mul,
    mul_comm, hai]

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.HigherOrderTerms
