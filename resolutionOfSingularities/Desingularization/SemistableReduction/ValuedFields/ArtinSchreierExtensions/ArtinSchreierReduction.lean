import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.ArtinSchreierRoot
open Polynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.ArtinSchreierDecomposition

variable {C : Type u} [Field C] [IsAlgClosed C] {p : ℕ} [hp : Fact p.Prime] [CharP C p]

variable (p) in
noncomputable def coefficient (N i : ℕ) (S : C[X]) : C :=
  ∑ j ∈ Finset.range (N + 1), root p j (S.coeff (i * p ^ j))

variable (p) in
open Classical in
noncomputable def generator (N i : ℕ) (S : C[X]) : C := if p ∣ i ∨ N < i then 0 else coefficient p N i S

variable (p) in
noncomputable def toFun (N : ℕ) (S : C[X]) : C[X] :=
  ∑ i ∈ Finset.range (N + 1), Polynomial.C (generator p N i S) * X ^ i

theorem lambda_add (N i : ℕ) (S T : C[X]) : coefficient p N i (S + T) = coefficient p N i S + coefficient p N i T := by
  simp [coefficient, coeff_add, root_add, Finset.sum_add_distrib]

theorem coefficient_sub (N i : ℕ) (S T : C[X]) : coefficient p N i (S - T) = coefficient p N i S - coefficient p N i T := by
  simp [coefficient, coeff_sub, root_sub, Finset.sum_sub_distrib]

theorem generator_add (N i : ℕ) (S T : C[X]) : generator p N i (S + T) = generator p N i S + generator p N i T := by
  unfold generator; split_ifs <;> simp [lambda_add]

theorem toFun_add (N : ℕ) (S T : C[X]) : toFun p N (S + T) = toFun p N S + toFun p N T := by
  simp only [toFun, ← Finset.sum_add_distrib, generator_add, C_add, add_mul]

variable (p) in
noncomputable def toRingHom (N : ℕ) : C[X] →+ C[X] := AddMonoidHom.mk' (toFun p N) (toFun_add N)

theorem decomposition_unique {i i' j j' : ℕ} (hi : ¬ p ∣ i) (hi' : ¬ p ∣ i') (h : i * p ^ j = i' * p ^ j') :
    i = i' ∧ j = j' := by
  have h0 : i ≠ 0 := fun h0 => hi (h0 ▸ dvd_zero p)
  have h0' : i' ≠ 0 := fun h0 => hi' (h0 ▸ dvd_zero p)
  have hpp : ∀ j, p ^ j ≠ 0 := fun j => pow_ne_zero _ hp.out.ne_zero
  have hv := congrArg (multiplicity p) h
  rw [padicValNat.mul h0 (hpp j), padicValNat.mul h0' (hpp j'), padicValNat.prime_pow,
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hi, padicValNat.eq_zero_of_not_dvd hi'] at hv
  simp only [zero_add] at hv
  subst hv
  exact ⟨Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (hpp j)) h, rfl⟩

theorem toFun_C (N : ℕ) (a : C) : toFun p N (Polynomial.C a) = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  unfold generator; split_ifs with h
  · simp
  · have hi : i ≠ 0 := fun h0 => h (Or.inl (h0 ▸ dvd_zero p))
    have : coefficient p N i (Polynomial.C a) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [coeff_C, if_neg (mul_ne_zero hi (pow_ne_zero _ hp.out.ne_zero)), root_zero]
    simp [this]

theorem toFun_monomial_mul_prime_pow {N i₀ j₀ : ℕ} (hi₀ : ¬ p ∣ i₀) (hN : i₀ * p ^ j₀ ≤ N) (a : C) :
    toFun p N (monomial (i₀ * p ^ j₀) a) = monomial i₀ (root p j₀ a) := by
  have hi0 : i₀ ≠ 0 := fun h0 => hi₀ (h0 ▸ dvd_zero p)
  have hle : i₀ ≤ i₀ * p ^ j₀ := Nat.le_mul_of_pos_right _ (pow_pos hp.out.pos _)
  have hj : j₀ < N + 1 := by
    have h1 : j₀ < p ^ j₀ := Nat.lt_pow_self hp.out.one_lt
    have h2 : p ^ j₀ ≤ i₀ * p ^ j₀ := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hi0)
    omega
  unfold toFun
  rw [Finset.sum_eq_single i₀]
  · have : generator p N i₀ (monomial (i₀ * p ^ j₀) a) = root p j₀ a := by
      unfold generator; rw [if_neg (by rw [not_or, not_lt]; exact ⟨hi₀, by omega⟩)]
      unfold coefficient
      rw [Finset.sum_eq_single j₀]
      · rw [Polynomial.coeff_monomial_apply, if_pos rfl]
      · intro j _ hj'
        rw [Polynomial.coeff_monomial_apply, if_neg, root_zero]
        intro h
        exact hj' ((Nat.pow_right_injective hp.out.two_le)
          (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hi0) h)).symm
      · intro h; exact absurd (Finset.mem_range.mpr hj) h
    rw [this, C_mul_X_pow_eq_monomial]
  · intro i _ hne
    have : generator p N i (monomial (i₀ * p ^ j₀) a) = 0 := by
      unfold generator; split_ifs with h
      · rfl
      · rw [not_or] at h
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [Polynomial.coeff_monomial_apply, if_neg, root_zero]
        intro h'
        exact hne (decomposition_unique hi₀ h.1 h').1.symm
    rw [this, map_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

theorem exists_reduction (N : ℕ) (S : C[X]) (hS : S.natDegree ≤ N) : S - toFun p N S ∈ polynomial p C := by
  have hsum := as_sum_range' S (N + 1) (by omega)
  have hPhi : toFun p N S = ∑ n ∈ Finset.range (N + 1), toFun p N (monomial n (S.coeff n)) := by
    conv_lhs => rw [hsum]
    exact map_sum (toRingHom p N) _ _
  rw [hPhi]
  nth_rw 1 [hsum]
  rw [← Finset.sum_sub_distrib]
  refine AddSubgroup.sum_mem _ fun n hn => ?_
  have hn' : n ≤ N := by have := Finset.mem_range.mp hn; omega
  by_cases h0 : n = 0
  · subst h0
    rw [monomial_zero_left, toFun_C, sub_zero]
    exact C_mem _
  · obtain ⟨e, n', hn'', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd h0 p hp.out.ne_one
    rw [mul_comm (p ^ e) n'] at hn' ⊢
    rw [toFun_monomial_mul_prime_pow hn'' hn']
    have := mono (p := p) n' e (root p e (S.coeff (n' * p ^ e)))
    rwa [root_pow] at this

end Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.ArtinSchreierDecomposition
