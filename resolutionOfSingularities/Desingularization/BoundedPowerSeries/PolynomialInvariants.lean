import Desingularization.BoundedPowerSeries.PowIndependent

universe u
namespace Desingularization.PolydiscAutomorphisms.AdditiveGroupInvariants

open Polynomial

section
variable {κ R : Type u} [Field κ] [CommRing R] [IsDomain R] [Algebra κ R]

noncomputable def invariants (γ : R →ₐ[κ] R[X]) : Subalgebra κ R :=
  AlgHom.equalizer γ (IsScalarTower.toAlgHom κ R R[X])

lemma mem_invariants_iff (γ : R →ₐ[κ] R[X]) {g : R} : g ∈ invariants γ ↔ γ g = C g := by
  simp [invariants, AlgHom.mem_equalizer]

variable (γ : R →ₐ[κ] R[X]) (h0 : ∀ g, (γ g).coeff 0 = g)
  (hit : ∀ g l m, (γ ((γ g).coeff m)).coeff l = ((l + m).choose l : R) * (γ g).coeff (l + m))
include h0

lemma mem_invariants_of_natDegree_eq_zero {g : R} (h : (γ g).natDegree = 0) : g ∈ invariants γ := by
  rw [mem_invariants_iff, eq_C_of_natDegree_eq_zero h, h0]

lemma ne_zero_of_natDegree_pos {g : R} (h : 0 < (γ g).natDegree) : γ g ≠ 0 := by
  intro h'
  rw [h'] at h
  simp at h

include hit

lemma leadingCoeff_mem_invariants (g : R) : (γ g).coeff (γ g).natDegree ∈ invariants γ := by
  rw [mem_invariants_iff]
  ext l
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · rw [h0, coeff_C_zero]
  · rw [hit, coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, coeff_C, if_neg (by omega)]

lemma natDegree_coeff_natDegree_sub (g : R) {l : ℕ} (hl : l ≤ (γ g).natDegree) (hc : (((γ g).natDegree.choose l : ℕ) : R) ≠ 0)
    (hg : γ g ≠ 0) : (γ ((γ g).coeff ((γ g).natDegree - l))).natDegree = l := by
  set n := (γ g).natDegree
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro l' hl'
    have hl'' : l < l' := by exact_mod_cast hl'
    rw [hit, coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  · rw [hit, show l + (n - l) = n by omega]
    exact mul_ne_zero hc (leadingCoeff_ne_zero.2 hg)

end

lemma choose_prime_pow_mul_prime_pow_modEq {p : ℕ} [hp : Fact p.Prime] (a r : ℕ) : (p ^ a * r).choose (p ^ a) ≡ r [MOD p] := by
  induction a with
  | zero => simp [Nat.ModEq]
  | succ a ih =>
    have hp0 : 0 < p := hp.out.pos
    refine (Choose.choose_modEq_choose_mod_mul_choose_div_nat).trans ?_
    have h1 : p ^ (a + 1) * r = p * (p ^ a * r) := by ring
    have h2 : p ^ (a + 1) = p * p ^ a := by ring
    rw [h1, h2, Nat.mul_mod_right, Nat.mul_mod_right, Nat.mul_div_cancel_left _ hp0,
      Nat.mul_div_cancel_left _ hp0, Nat.choose_self, one_mul]
    exact ih

section
variable {κ R : Type u} [Field κ] [CommRing R] [IsDomain R] [Algebra κ R] {p : ℕ} [hp : Fact p.Prime]
  [CharP R p]
variable (γ : R →ₐ[κ] R[X]) (h0 : ∀ g, (γ g).coeff 0 = g)
  (hit : ∀ g l m, (γ ((γ g).coeff m)).coeff l = ((l + m).choose l : R) * (γ g).coeff (l + m))
include h0 hit

lemma natDegree_coeff_natDegree_sub_prime_pow (g : R) (a r : ℕ) (hr : ¬ p ∣ r) (hn : (γ g).natDegree = p ^ a * r) (hpos : 0 < r) :
    (γ ((γ g).coeff ((γ g).natDegree - p ^ a))).natDegree = p ^ a := by
  have hg : γ g ≠ 0 := by
    apply ne_zero_of_natDegree_pos γ h0
    rw [hn]
    exact Nat.mul_pos (pow_pos hp.out.pos _) hpos
  apply natDegree_coeff_natDegree_sub γ h0 hit g
  · rw [hn]
    exact Nat.le_mul_of_pos_right _ hpos
  · rw [hn, Ne, CharP.cast_eq_zero_iff R p]
    intro h
    apply hr
    have := (choose_prime_pow_mul_prime_pow_modEq (p := p) a r)
    rw [Nat.ModEq, Nat.mod_eq_zero_of_dvd h] at this
    exact Nat.dvd_of_mod_eq_zero this.symm
  · exact hg

end
end Desingularization.PolydiscAutomorphisms.AdditiveGroupInvariants
