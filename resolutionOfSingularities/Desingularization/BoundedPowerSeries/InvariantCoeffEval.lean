import Desingularization.BoundedPowerSeries.PolynomialInvariants

universe u
namespace Desingularization.PolydiscAutomorphisms.AdditiveGroupInvariants

open Polynomial

section
variable {κ R : Type u} [Field κ] [CommRing R] [IsDomain R] [Algebra κ R]

lemma apply_eval_eq_comp (γ : R →ₐ[κ] R[X]) (S : R) (P : R[X]) (hP : ∀ k, P.coeff k ∈ invariants γ) :
    γ (P.eval S) = P.comp (γ S) := by
  rw [eval_eq_sum_range, comp, eval₂_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, (mem_invariants_iff γ).1 (hP k)]

lemma eq_zero_of_eval_eq_zero_of_coeff_mem_invariants (γ : R →ₐ[κ] R[X]) (S : R) (hq : 0 < (γ S).natDegree) (P : R[X])
    (hP : ∀ k, P.coeff k ∈ invariants γ) (h : P.eval S = 0) : P = 0 := by
  by_contra hP0
  have h1 := apply_eval_eq_comp γ S P hP
  rw [h, map_zero] at h1
  have h2 : (P.comp (γ S)).leadingCoeff ≠ 0 := by
    rw [leadingCoeff_comp (by omega)]
    exact mul_ne_zero (leadingCoeff_ne_zero.2 hP0)
      (pow_ne_zero _ (leadingCoeff_ne_zero.2 (by intro h'; rw [h'] at hq; simp at hq)))
  rw [← h1] at h2
  simp at h2

variable {p : ℕ} [hp : Fact p.Prime] [hcp : CharP R p]
variable (γ : R →ₐ[κ] R[X]) (h0 : ∀ g, (γ g).coeff 0 = g)
  (hit : ∀ g l m, (γ ((γ g).coeff m)).coeff l = ((l + m).choose l : R) * (γ g).coeff (l + m))
include h0 hit hp hcp

lemma natDegree_dvd_natDegree_of_minimal (S : R) (hq : 0 < (γ S).natDegree)
    (hmin : ∀ g, 0 < (γ g).natDegree → (γ S).natDegree ≤ (γ g).natDegree) (g : R) :
    (γ S).natDegree ∣ (γ g).natDegree := by
  set q := (γ S).natDegree with hqdef
  rcases Nat.eq_zero_or_pos (γ g).natDegree with hn | hn
  · rw [hn]; exact dvd_zero _
  obtain ⟨a, r, hr, hra⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.out.ne_one
  have hrpos : 0 < r := Nat.pos_of_ne_zero (by rintro rfl; simp at hra; omega)
  have h1 := natDegree_coeff_natDegree_sub_prime_pow (p := p) γ h0 hit g a r hr hra hrpos
  have hqa : q ≤ p ^ a := by
    have := hmin _ (by rw [h1]; exact pow_pos hp.out.pos _); rwa [h1] at this
  obtain ⟨b, r', hr', hrb⟩ := Nat.exists_eq_pow_mul_and_not_dvd hq.ne' p hp.out.ne_one
  have hr'pos : 0 < r' := Nat.pos_of_ne_zero (by rintro rfl; simp at hrb; omega)
  have h2 := natDegree_coeff_natDegree_sub_prime_pow (p := p) γ h0 hit S b r' hr' hrb hr'pos
  have hqb : q ≤ p ^ b := by
    have := hmin _ (by rw [h2]; exact pow_pos hp.out.pos _); rwa [h2] at this
  have hbq : p ^ b ≤ q := Nat.le_of_dvd hq ⟨r', hrb⟩
  have hqe : q = p ^ b := le_antisymm hqb hbq
  rw [hqe] at hqa
  have hba : b ≤ a := (Nat.pow_le_pow_iff_right hp.out.one_lt).1 hqa
  rw [hqe, hra]
  exact Dvd.dvd.mul_right (pow_dvd_pow p hba) r

lemma exists_leadingCoeff_pow_mul_eq_eval (S : R) (hq : 0 < (γ S).natDegree)
    (hmin : ∀ g, 0 < (γ g).natDegree → (γ S).natDegree ≤ (γ g).natDegree) (g : R) :
    ∃ (N : ℕ) (P : R[X]), (∀ k, P.coeff k ∈ invariants γ) ∧
      ((γ S).coeff (γ S).natDegree) ^ N * g = P.eval S := by
  set q := (γ S).natDegree with hqdef
  set a := (γ S).coeff q with hadef
  have hS0 : γ S ≠ 0 := ne_zero_of_natDegree_pos γ h0 hq
  have ha0 : a ≠ 0 := leadingCoeff_ne_zero.2 hS0
  have haI : a ∈ invariants γ := leadingCoeff_mem_invariants γ h0 hit S
  suffices H : ∀ n g, (γ g).natDegree = n → ∃ (N : ℕ) (P : R[X]), (∀ k, P.coeff k ∈ invariants γ) ∧
      a ^ N * g = P.eval S from H _ g rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro g hn
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · refine ⟨0, C g, fun k => ?_, by simp⟩
    rw [coeff_C]; split_ifs
    · exact mem_invariants_of_natDegree_eq_zero γ h0 hn
    · exact (invariants γ).zero_mem
  obtain ⟨m, hm⟩ := natDegree_dvd_natDegree_of_minimal (p := p) γ h0 hit S hq hmin g
  rw [hn] at hm
  set c := (γ g).coeff n with hcdef
  have hg0 : γ g ≠ 0 := ne_zero_of_natDegree_pos γ h0 (hn ▸ hnpos)
  have hc0 : c ≠ 0 := by rw [hcdef, ← hn]; exact leadingCoeff_ne_zero.2 hg0
  have hcI : c ∈ invariants γ := by rw [hcdef, ← hn]; exact leadingCoeff_mem_invariants γ h0 hit g
  set h := a ^ m * g - c * S ^ m with hhdef
  have hgh : γ h = C a ^ m * γ g - C c * (γ S) ^ m := by
    rw [hhdef, map_sub, map_mul, map_pow, map_mul, map_pow, (mem_invariants_iff γ).1 haI, (mem_invariants_iff γ).1 hcI]
  have hP1 : (C a ^ m * γ g).natDegree = n := by
    rw [← C_pow, natDegree_C_mul (pow_ne_zero _ ha0), hn]
  have hP2 : (C c * (γ S) ^ m).natDegree = n := by
    rw [natDegree_C_mul hc0, natDegree_pow, hm, mul_comm]
  have hP1ne : C a ^ m * γ g ≠ 0 := by
    rw [← C_pow]; exact mul_ne_zero (C_ne_zero.2 (pow_ne_zero _ ha0)) hg0
  have hP2ne : C c * (γ S) ^ m ≠ 0 := mul_ne_zero (C_ne_zero.2 hc0) (pow_ne_zero _ hS0)
  have hlt : (γ h).degree < n := by
    rw [hgh]
    have := degree_sub_lt (p := C a ^ m * γ g) (q := C c * (γ S) ^ m)
      (by rw [degree_eq_natDegree hP1ne, degree_eq_natDegree hP2ne, hP1, hP2]) hP1ne
      (by
        rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_pow, leadingCoeff_pow, leadingCoeff_C,
          leadingCoeff_C]
        change a ^ m * (γ g).coeff (γ g).natDegree = c * (γ S).coeff (γ S).natDegree ^ m
        rw [hn, mul_comm])
    rwa [degree_eq_natDegree hP1ne, hP1] at this
  have hlt' : (γ h).natDegree < n := by
    by_cases h0' : γ h = 0
    · rw [h0', natDegree_zero]; exact hnpos
    · exact (natDegree_lt_iff_degree_lt h0').2 hlt
  obtain ⟨N, P, hP, hPe⟩ := ih _ hlt' h rfl
  refine ⟨N + m, P + C (a ^ N * c) * X ^ m, fun k => ?_, ?_⟩
  · rw [coeff_add, coeff_C_mul_X_pow]
    refine (invariants γ).add_mem (hP k) ?_
    split_ifs
    · exact (invariants γ).mul_mem ((invariants γ).pow_mem haI _) hcI
    · exact (invariants γ).zero_mem
  · rw [eval_add, ← hPe, eval_mul, eval_C, eval_pow, eval_X, hhdef]
    ring

end
end Desingularization.PolydiscAutomorphisms.AdditiveGroupInvariants
