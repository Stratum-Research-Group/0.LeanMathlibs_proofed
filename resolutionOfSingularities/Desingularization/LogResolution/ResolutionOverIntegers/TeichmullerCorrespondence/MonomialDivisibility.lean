import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.AlgebraicPreliminaries.RegularLocalRing
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open IsLocalRing
universe u

namespace DvdMonomialIsUnitMulMonomial

theorem prod_pow_add_single {R : Type*} [CommMonoid R] {s : ℕ} (x : Fin s → R) (b : Fin s → ℕ) (l : Fin s) :
    ∏ j, x j ^ (b j + (Pi.single l 1 : Fin s → ℕ) j) = x l * ∏ j, x j ^ b j := by
  simp_rw [pow_add]
  rw [Finset.prod_mul_distrib, mul_comm]
  congr 1
  rw [Fintype.prod_eq_single l (fun j hj => by simp [Pi.single_eq_of_ne hj])]
  simp

theorem exists_isUnit_mul_prod_pow_of_dvd_prod_pow {R : Type*} [CommRing R] [IsDomain R] {s : ℕ} (x : Fin s → R) (hp : ∀ l, Prime (x l)) :
    ∀ (n : ℕ) (b : Fin s → ℕ), ∑ l, b l = n → ∀ d : R, d ∣ ∏ l, x l ^ b l →
      ∃ (μ : Fin s → ℕ) (w : R), IsUnit w ∧ d = w * ∏ l, x l ^ μ l ∧ ∀ l, μ l ≤ b l := by
  intro n
  induction n with
  | zero =>
    intro b hb d hd
    have hb0 : ∀ l, b l = 0 := fun l => (Finset.sum_eq_zero_iff.mp hb) l (Finset.mem_univ l)
    have h1 : ∏ l, x l ^ b l = 1 := by simp [hb0]
    rw [h1] at hd
    exact ⟨0, d, isUnit_of_dvd_one hd, by simp, fun l => by simp⟩
  | succ n ih =>
    intro b hb d hd
    obtain ⟨l, hl⟩ : ∃ l, b l ≠ 0 := by
      by_contra h
      have h' : ∀ l, b l = 0 := fun l => by
        by_contra h2
        exact h ⟨l, h2⟩
      simp [h'] at hb
    set b' : Fin s → ℕ := fun j => b j - (Pi.single l 1 : Fin s → ℕ) j with hb'def
    have hbb : ∀ j, b j = b' j + (Pi.single l 1 : Fin s → ℕ) j := by
      intro j
      by_cases hj : j = l
      · subst hj; simp [hb'def]; omega
      · simp [hb'def, Pi.single_eq_of_ne hj]
    have hprod : ∏ j, x j ^ b j = x l * ∏ j, x j ^ b' j := by
      rw [← prod_pow_add_single]
      exact Finset.prod_congr rfl (fun j _ => by rw [← hbb j])
    have hsum : ∑ j, b' j = n := by
      have : ∑ j, b j = ∑ j, b' j + ∑ j, (Pi.single l 1 : Fin s → ℕ) j := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun j _ => hbb j)
      rw [this, Finset.sum_pi_single'] at hb
      simp at hb
      omega
    have hx0 : x l ≠ 0 := (hp l).ne_zero
    obtain ⟨e, he⟩ := hd
    rw [hprod] at he
    have hdiv : x l ∣ d * e := ⟨_, he.symm⟩
    rcases (hp l).dvd_or_dvd hdiv with ⟨d', hd'⟩ | ⟨e', he'⟩
    · have hc : d' * e = ∏ j, x j ^ b' j := by
        apply mul_left_cancel₀ hx0
        rw [he, hd']
        ring
      obtain ⟨μ, w, hw, hdw, hμ⟩ := ih b' hsum d' ⟨e, hc.symm⟩
      refine ⟨fun j => μ j + (Pi.single l 1 : Fin s → ℕ) j, w, hw, ?_, ?_⟩
      · rw [prod_pow_add_single, hd', hdw]
        ring
      · intro j
        rw [hbb j]
        exact Nat.add_le_add_right (hμ j) _
    · have hc : d * e' = ∏ j, x j ^ b' j := by
        apply mul_left_cancel₀ hx0
        rw [he, he']
        ring
      obtain ⟨μ, w, hw, hdw, hμ⟩ := ih b' hsum d ⟨e', hc.symm⟩
      refine ⟨μ, w, hw, hdw, fun j => ?_⟩
      rw [hbb j]
      exact le_trans (hμ j) (Nat.le_add_right _ _)

end DvdMonomialIsUnitMulMonomial

open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DvdMonomialIsUnitMulMonomial in
theorem dvdMonomialIsUnitMulMonomial : DvdMonomialIsUnitMulMonomial.{u} := by
  intro R _ _ _ s x b d hx hd
  obtain ⟨hm, hli⟩ := hx
  have : IsDomain R := IsRegularLocalRing.isDomain R
  have hp : ∀ l, Prime (x l) := by
    intro l
    have hne : x l ≠ 0 := by
      intro h0
      apply IsRegularLocalRing.notMem_maximalIdeal_sq x hm hli l
      rw [h0]
      exact Submodule.zero_mem _
    exact (Ideal.span_singleton_prime hne).mp (IsRegularLocalRing.isPrime_span_singleton x hm hli l)
  exact exists_isUnit_mul_prod_pow_of_dvd_prod_pow x hp _ b rfl d hd

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
