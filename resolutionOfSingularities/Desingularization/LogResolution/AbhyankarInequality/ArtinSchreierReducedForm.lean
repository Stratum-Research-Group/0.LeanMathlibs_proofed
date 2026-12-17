import Desingularization.LogResolution.AbhyankarInequality.ArtinSchreierImage
open Polynomial

universe u
namespace Desingularization.LogResolution.Henselization.ArtinSchreierReducedForm

variable {C : Type u} [Field C] [IsAlgClosed C] {p : ℕ} [hp : Fact p.Prime] [CharP C p]

variable (p) in
noncomputable def rootSumCoeff (N i : ℕ) (S : C[X]) : C :=
  ∑ j ∈ Finset.range (N + 1), pPowRoot p j (S.coeff (i * p ^ j))

variable (p) in
open Classical in
noncomputable def reducedCoeff (N i : ℕ) (S : C[X]) : C := if p ∣ i ∨ N < i then 0 else rootSumCoeff p N i S

variable (p) in
noncomputable def artinSchreierReducedForm (N : ℕ) (S : C[X]) : C[X] :=
  ∑ i ∈ Finset.range (N + 1), Polynomial.C (reducedCoeff p N i S) * X ^ i

theorem rootSumCoeff_add (N i : ℕ) (S T : C[X]) : rootSumCoeff p N i (S + T) = rootSumCoeff p N i S + rootSumCoeff p N i T := by
  simp [rootSumCoeff, coeff_add, pPowRoot_add, Finset.sum_add_distrib]

theorem rootSumCoeff_sub (N i : ℕ) (S T : C[X]) : rootSumCoeff p N i (S - T) = rootSumCoeff p N i S - rootSumCoeff p N i T := by
  simp [rootSumCoeff, coeff_sub, pPowRoot_sub, Finset.sum_sub_distrib]

theorem reducedCoeff_add (N i : ℕ) (S T : C[X]) : reducedCoeff p N i (S + T) = reducedCoeff p N i S + reducedCoeff p N i T := by
  unfold reducedCoeff; split_ifs <;> simp [rootSumCoeff_add]

theorem artinSchreierReducedForm_add (N : ℕ) (S T : C[X]) : artinSchreierReducedForm p N (S + T) = artinSchreierReducedForm p N S + artinSchreierReducedForm p N T := by
  simp only [artinSchreierReducedForm, ← Finset.sum_add_distrib, reducedCoeff_add, C_add, add_mul]

variable (p) in
noncomputable def artinSchreierReducedFormHom (N : ℕ) : C[X] →+ C[X] := AddMonoidHom.mk' (artinSchreierReducedForm p N) (artinSchreierReducedForm_add N)

theorem eq_and_eq_of_mul_pow_eq {i i' j j' : ℕ} (hi : ¬ p ∣ i) (hi' : ¬ p ∣ i') (h : i * p ^ j = i' * p ^ j') :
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

theorem artinSchreierReducedForm_C (N : ℕ) (a : C) : artinSchreierReducedForm p N (Polynomial.C a) = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  unfold reducedCoeff; split_ifs with h
  · simp
  · have hi : i ≠ 0 := fun h0 => h (Or.inl (h0 ▸ dvd_zero p))
    have : rootSumCoeff p N i (Polynomial.C a) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [coeff_C, if_neg (mul_ne_zero hi (pow_ne_zero _ hp.out.ne_zero)), pPowRoot_zero]
    simp [this]

theorem artinSchreierReducedForm_monomial {N i₀ j₀ : ℕ} (hi₀ : ¬ p ∣ i₀) (hN : i₀ * p ^ j₀ ≤ N) (a : C) :
    artinSchreierReducedForm p N (monomial (i₀ * p ^ j₀) a) = monomial i₀ (pPowRoot p j₀ a) := by
  have hi0 : i₀ ≠ 0 := fun h0 => hi₀ (h0 ▸ dvd_zero p)
  have hle : i₀ ≤ i₀ * p ^ j₀ := Nat.le_mul_of_pos_right _ (pow_pos hp.out.pos _)
  have hj : j₀ < N + 1 := by
    have h1 : j₀ < p ^ j₀ := Nat.lt_pow_self hp.out.one_lt
    have h2 : p ^ j₀ ≤ i₀ * p ^ j₀ := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hi0)
    omega
  unfold artinSchreierReducedForm
  rw [Finset.sum_eq_single i₀]
  · have : reducedCoeff p N i₀ (monomial (i₀ * p ^ j₀) a) = pPowRoot p j₀ a := by
      unfold reducedCoeff; rw [if_neg (by rw [not_or, not_lt]; exact ⟨hi₀, by omega⟩)]
      unfold rootSumCoeff
      rw [Finset.sum_eq_single j₀]
      · rw [Polynomial.coeff_monomial_apply, if_pos rfl]
      · intro j _ hj'
        rw [Polynomial.coeff_monomial_apply, if_neg, pPowRoot_zero]
        intro h
        exact hj' ((Nat.pow_right_injective hp.out.two_le)
          (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hi0) h)).symm
      · intro h; exact absurd (Finset.mem_range.mpr hj) h
    rw [this, C_mul_X_pow_eq_monomial]
  · intro i _ hne
    have : reducedCoeff p N i (monomial (i₀ * p ^ j₀) a) = 0 := by
      unfold reducedCoeff; split_ifs with h
      · rfl
      · rw [not_or] at h
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [Polynomial.coeff_monomial_apply, if_neg, pPowRoot_zero]
        intro h'
        exact hne (eq_and_eq_of_mul_pow_eq hi₀ h.1 h').1.symm
    rw [this, map_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

theorem sub_artinSchreierReducedForm_mem_artinSchreierImage (N : ℕ) (S : C[X]) (hS : S.natDegree ≤ N) : S - artinSchreierReducedForm p N S ∈ artinSchreierImage p C := by
  have hsum := as_sum_range' S (N + 1) (by omega)
  have hPhi : artinSchreierReducedForm p N S = ∑ n ∈ Finset.range (N + 1), artinSchreierReducedForm p N (monomial n (S.coeff n)) := by
    conv_lhs => rw [hsum]
    exact map_sum (artinSchreierReducedFormHom p N) _ _
  rw [hPhi]
  nth_rw 1 [hsum]
  rw [← Finset.sum_sub_distrib]
  refine AddSubgroup.sum_mem _ fun n hn => ?_
  have hn' : n ≤ N := by have := Finset.mem_range.mp hn; omega
  by_cases h0 : n = 0
  · subst h0
    rw [monomial_zero_left, artinSchreierReducedForm_C, sub_zero]
    exact C_mem_artinSchreierImage _
  · obtain ⟨e, n', hn'', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd h0 p hp.out.ne_one
    rw [mul_comm (p ^ e) n'] at hn' ⊢
    rw [artinSchreierReducedForm_monomial hn'' hn']
    have := monomial_sub_monomial_mem_artinSchreierImage (p := p) n' e (pPowRoot p e (S.coeff (n' * p ^ e)))
    rwa [pPowRoot_pow] at this

end Desingularization.LogResolution.Henselization.ArtinSchreierReducedForm
