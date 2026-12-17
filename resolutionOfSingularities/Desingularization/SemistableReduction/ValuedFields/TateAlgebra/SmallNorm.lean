import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.IntegralSubring
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.OrthogonalTruncation
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

section
variable {σ : Type} {Q : Type u} [Field Q] {p : ℕ} [Fact p.Prime] [CharP Q p]

lemma pow_char_eq (f : MvPowerSeries σ Q) :
    f ^ p = (f.expand p (Fact.out : p.Prime).ne_zero).map (frobenius Q p) := by
  have : ExpChar Q p := ExpChar.prime (Fact.out)
  exact (map_frobenius_expand p _).symm

lemma coeff_pow_char_smul (f : MvPowerSeries σ Q) (M : σ →₀ ℕ) :
    coeff (p • M) (f ^ p) = coeff M f ^ p := by
  rw [pow_char_eq, coeff_map, coeff_expand_smul, frobenius_def]

lemma coeff_pow_char_of_not_dvd (f : MvPowerSeries σ Q) {N : σ →₀ ℕ} {i : σ} (h : ¬ p ∣ N i) :
    coeff N (f ^ p) = 0 := by
  rw [pow_char_eq, coeff_map, coeff_expand_of_not_dvd p _ f h, map_zero]

end

section
variable {σ : Type} {Q : Type u} [Field Q]

def LiesBelow (T : σ →₀ ℕ) (g : MvPowerSeries σ Q) : Prop := ∀ A, coeff A g ≠ 0 → A ≤ T

lemma smallNorm_mul {T T' : σ →₀ ℕ} {g h : MvPowerSeries σ Q} (hg : LiesBelow T g) (hh : LiesBelow T' h) :
    LiesBelow (T + T') (g * h) ∧ coeff (T + T') (g * h) = coeff T g * coeff T' h := by
  classical
  refine ⟨fun A hA => ?_, ?_⟩
  · rw [coeff_mul] at hA
    obtain ⟨⟨a, b⟩, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hA
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    rw [← hab]
    exact add_le_add (hg a (left_ne_zero_of_mul hne)) (hh b (right_ne_zero_of_mul hne))
  · rw [coeff_mul, Finset.sum_eq_single (T, T')]
    · rintro ⟨a, b⟩ hab hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
      by_contra hz
      have ha := hg a (left_ne_zero_of_mul hz)
      have hb := hh b (right_ne_zero_of_mul hz)
      apply hne
      have e1 : a = T := by
        ext i
        have h1 := ha i; have h2 := hb i
        have h3 := congrArg (fun F : σ →₀ ℕ => F i) hab
        simp only [Finsupp.add_apply] at h3
        omega
      have e2 : b = T' := by
        ext i
        have h1 := ha i; have h2 := hb i
        have h3 := congrArg (fun F : σ →₀ ℕ => F i) hab
        simp only [Finsupp.add_apply] at h3
        omega
      rw [e1, e2]
    · intro h; exfalso; apply h; rw [Finset.HasAntidiagonal.mem_antidiagonal]

lemma smallNorm_pow {T : σ →₀ ℕ} {g : MvPowerSeries σ Q} (hg : LiesBelow T g) (n : ℕ) :
    LiesBelow (n • T) (g ^ n) ∧ coeff (n • T) (g ^ n) = coeff T g ^ n := by
  classical
  induction n with
  | zero =>
    refine ⟨fun A hA => ?_, ?_⟩
    · simp only [pow_zero, zero_smul] at hA ⊢
      rw [coeff_one] at hA
      by_contra h; exact hA (if_neg (fun e => h (le_of_eq e)))
    · simp
  | succ n ih =>
    obtain ⟨h1, h2⟩ := smallNorm_mul ih.1 hg
    rw [pow_succ, succ_nsmul, pow_succ]
    exact ⟨h1, by rw [h2, ih.2]⟩

lemma smallNorm_prod {ι : Type*} (s : Finset ι) (T : ι → σ →₀ ℕ) (g : ι → MvPowerSeries σ Q)
    (hg : ∀ i, LiesBelow (T i) (g i)) :
    LiesBelow (∑ i ∈ s, T i) (∏ i ∈ s, g i) ∧
      coeff (∑ i ∈ s, T i) (∏ i ∈ s, g i) = ∏ i ∈ s, coeff (T i) (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun A hA => ?_, ?_⟩
    · simp only [Finset.prod_empty, Finset.sum_empty] at hA ⊢
      rw [coeff_one] at hA
      by_contra h; exact hA (if_neg (fun e => h (le_of_eq e)))
    · simp
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := smallNorm_mul (hg a) ih.1
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    exact ⟨h1, by rw [h2, ih.2]⟩

lemma smallNorm_C_mul_X [DecidableEq σ] (c : Q) (i : σ) :
    LiesBelow (Finsupp.single i 1) (C c + X i : MvPowerSeries σ Q) ∧
      coeff (Finsupp.single i 1) (C c + X i : MvPowerSeries σ Q) = 1 := by
  refine ⟨fun A hA => ?_, ?_⟩
  · rw [map_add, coeff_C, coeff_X] at hA
    by_cases h0 : A = 0
    · rw [h0]; exact zero_le
    by_cases h1 : A = Finsupp.single i 1
    · rw [h1]
    · simp [h0, h1] at hA
  · rw [map_add, coeff_C, coeff_X, if_neg, if_pos rfl, zero_add]
    exact (Finsupp.single_ne_zero.2 one_ne_zero)

end

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {p j : ℕ}

noncomputable def embedding (K : Fin j → Fin p) : Fin j →₀ ℕ := ∑ i, (K i : ℕ) • Finsupp.single i 1

lemma embedding_apply (K : Fin j → Fin p) (i : Fin j) : embedding K i = K i := by
  classical
  simp [embedding, Finsupp.finsetSum_apply, Finsupp.single_apply]

noncomputable def prime (u : Fin j → Q) (I : Fin j → Fin p) : MvPowerSeries (Fin j) Q :=
  ∏ i, (C (u i) + X i) ^ (I i : ℕ)

lemma smallNorm_polynomial (u : Fin j → Q) (I : Fin j → Fin p) :
    LiesBelow (embedding I) (prime u I) ∧ coeff (embedding I) (prime u I) = 1 := by
  classical
  have h := smallNorm_prod Finset.univ (fun i => (I i : ℕ) • Finsupp.single i 1)
    (fun i => (C (u i) + X i : MvPowerSeries (Fin j) Q) ^ (I i : ℕ))
    (fun i => (smallNorm_pow (smallNorm_C_mul_X (u i) i).1 _).1)
  refine ⟨h.1, ?_⟩
  rw [prime, embedding, h.2]
  exact Finset.prod_eq_one fun i _ => by rw [(smallNorm_pow (smallNorm_C_mul_X (u i) i).1 _).2, (smallNorm_C_mul_X (u i) i).2, one_pow]

lemma mem_integers_C_mul_X (c : Q) (hc : ‖c‖ ≤ 1) (i : Fin j) : integralElements (C c + X i : MvPowerSeries (Fin j) Q) :=
  fun A => by
  classical
  rw [map_add, coeff_C, coeff_X]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · split_ifs <;> simp [hc]
  · split_ifs <;> simp

lemma coeff_embedding_add (u : Fin j → Q) (I K : Fin j → Fin p) (g : MvPowerSeries (Fin j) Q)
    (hg : ∀ N i, ¬ p ∣ N i → coeff N g = 0) (M : Fin j →₀ ℕ) :
    coeff (embedding K + p • M) (prime u I * g) = coeff (embedding K) (prime u I) * coeff (p • M) g := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (embedding K, p • M)]
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    by_contra hz
    have ha := (smallNorm_polynomial u I).1 a (left_ne_zero_of_mul hz)
    have hb : ∀ i, p ∣ b i := fun i => by
      by_contra hd; exact right_ne_zero_of_mul hz (hg b i hd)
    have e1 : a = embedding K := by
      ext i
      have h1 := ha i
      rw [embedding_apply] at h1 ⊢
      have hI := (I i).isLt
      have hK := (K i).isLt
      have h3 := congrArg (fun F : Fin j →₀ ℕ => F i) hab
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, embedding_apply] at h3
      obtain ⟨t, ht⟩ := hb i
      rw [ht] at h3
      have h4 : (a i + p * t) % p = ((K i : ℕ) + p * M i) % p := by rw [h3]
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt hK] at h4
      exact h4
    apply hne
    have e2 : b = p • M := by
      rw [e1] at hab; exact add_left_cancel hab
    rw [e1, e2]
  · intro h; exfalso; apply h; rw [Finset.HasAntidiagonal.mem_antidiagonal]

lemma norm_linearCombination_le_max (c : (Fin j → Fin p) → (Fin j → Fin p) → Q) (hc1 : ∀ I K, ‖c I K‖ ≤ 1)
    (hcd : ∀ I, c I I = 1) (hc0 : ∀ I K, ¬ (∀ i, K i ≤ I i) → c I K = 0)
    (a : (Fin j → Fin p) → Q) {B : ℝ} (hB : ∀ K, ‖∑ I, c I K * a I‖ ≤ B) (K : Fin j → Fin p) :
    ‖a K‖ ≤ B := by
  classical
  suffices h : ∀ n K, (∑ i, (p - 1 - (K i : ℕ))) = n → ‖a K‖ ≤ B from h _ K rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro K hμ
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB K)
  have hsplit := Finset.add_sum_erase Finset.univ (fun I => c I K * a I) (Finset.mem_univ K)
  simp only [hcd, one_mul] at hsplit
  have hrest : ‖∑ I ∈ Finset.univ.erase K, c I K * a I‖ ≤ B := by
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB0
    intro I hI
    have hIK : I ≠ K := Finset.ne_of_mem_erase hI
    by_cases hle : ∀ i, K i ≤ I i
    · rw [norm_mul]
      have hlt : (∑ i, (p - 1 - (I i : ℕ))) < n := by
        rw [← hμ]
        apply Finset.sum_lt_sum
        · intro i _; have h1 := Fin.le_iff_val_le_val.1 (hle i); omega
        · obtain ⟨i, hi⟩ : ∃ i, I i ≠ K i := by
            by_contra h; push Not at h; exact hIK (funext h)
          refine ⟨i, Finset.mem_univ _, ?_⟩
          have h1 := Fin.le_iff_val_le_val.1 (hle i)
          have h2 : (I i : ℕ) ≠ K i := fun e => hi (Fin.ext e)
          have h3 := (I i).isLt
          omega
      have hI' := ih _ hlt I rfl
      calc ‖c I K‖ * ‖a I‖ ≤ 1 * B := mul_le_mul (hc1 I K) hI' (norm_nonneg _) zero_le_one
        _ = B := one_mul B
    · rw [hc0 I K hle, zero_mul, norm_zero]; exact hB0
  rw [eq_sub_of_add_eq hsplit]
  rw [sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hB K) ?_)
  rw [norm_neg]; exact hrest

end

theorem norm_add_le_max {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {p : ℕ} [Fact p.Prime] [CharP Q p]
    {j : ℕ} (u : Fin j → Q) (hu : ∀ i, ‖u i‖ ≤ 1) (f : (Fin j → Fin p) → MvPowerSeries (Fin j) Q)
    (hf : ∀ I, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (f I)) (I₀ : Fin j → Fin p) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (f I₀) ^ p ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ I, (∏ i, (C (u i) + X i) ^ (I i : ℕ)) * f I ^ p) := by
  classical
  have hPint : ∀ I : Fin j → Fin p, integralElements (prime u I) := fun I =>
    integralSubring_prod Finset.univ _ (fun i => integralSubring_pow (mem_integers_C_mul_X (u i) (hu i) i) _)
  have hSb : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded (∑ I, prime u I * f I ^ p) :=
    hasBoundedCoeffs_sum _ _ (fun I _ => hasBoundedCoeffs_mul ⟨1, hPint I⟩ (hasBoundedCoeffs_pow (hf I) p))
  have hcoef : ∀ (M : Fin j →₀ ℕ) (K : Fin j → Fin p), coeff (embedding K + p • M) (∑ I, prime u I * f I ^ p) =
      ∑ I, coeff (embedding K) (prime u I) * coeff M (f I) ^ p := by
    intro M K
    rw [map_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [← coeff_pow_char_smul]
    exact coeff_embedding_add u I K _ (fun N i h => coeff_pow_char_of_not_dvd _ h) M
  show Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (f I₀) ^ p ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ I, prime u I * f I ^ p)
  rw [← supNorm_pow (hf I₀) p]
  refine supNorm_le (supNorm_nonneg _) fun N => ?_
  by_cases hd : ∀ i, p ∣ N i
  · set M : Fin j →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => N i / p with hM
    have hN : N = p • M := by
      ext i; simp [M, Nat.mul_div_cancel' (hd i)]
    rw [hN, coeff_pow_char_smul]
    refine norm_linearCombination_le_max (fun I K => coeff (embedding K) (prime u I)) (fun I K => hPint I _)
      (fun I => (smallNorm_polynomial u I).2) ?_ (fun I => coeff M (f I) ^ p) (fun K => ?_) I₀
    · intro I K hn
      by_contra hz
      exact hn fun i => Fin.le_iff_val_le_val.2 (by
        have h1 := (smallNorm_polynomial u I).1 _ hz i
        rwa [embedding_apply, embedding_apply] at h1)
    · rw [← hcoef]; exact norm_coeff_le_supNorm hSb _
  · push Not at hd
    obtain ⟨i, hi⟩ := hd
    rw [coeff_pow_char_of_not_dvd _ hi, norm_zero]; exact supNorm_nonneg _

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.OrthogonalTruncation
