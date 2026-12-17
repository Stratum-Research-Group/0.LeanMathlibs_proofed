import Desingularization.BoundedPowerSeries.PowMulMonomialExpansion

universe u
namespace Desingularization.PolydiscAutomorphisms.AdditiveGroupInvariants

open Polynomial

section
variable {κ R : Type u} [Field κ] [CommRing R] [IsDomain R] [Algebra κ R] {p : ℕ} [hp : Fact p.Prime]
  [CharP R p]

lemma coeff_sum_monomialProd_mul_X_pow_mul_pow {s : ℕ} (w : Fin s → R) (P : (Fin (s + 1) → Fin p) → R[X]) (l0 : Fin p) (m : ℕ) :
    (∑ l : Fin p, ∑ J : Fin s → Fin p, C (monomialProd w J) * X ^ (l : ℕ) * P (Fin.cons l J) ^ p).coeff
      ((l0 : ℕ) + p * m) = ∑ J : Fin s → Fin p, monomialProd w J * ((P (Fin.cons l0 J)).coeff m) ^ p := by
  rw [finsetSum_coeff, Finset.sum_eq_single l0]
  · rw [finsetSum_coeff]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', if_pos (by omega), coeff_pow_char,
      show (l0 : ℕ) + p * m - l0 = p * m by omega, if_pos (dvd_mul_right p m),
      Nat.mul_div_cancel_left _ hp.out.pos]
  · intro l _ hl
    rw [finsetSum_coeff]
    refine Finset.sum_eq_zero fun J _ => ?_
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul', coeff_pow_char]
    split_ifs with h1 h2
    · exact (false_of_dvd_add_sub_of_ne hp.out.pos l0.2 l.2 (fun h => hl (Fin.ext h)) (dvd_mul_right p m) h1 h2).elim
    · simp
    · simp
  · simp

lemma eq_zero_of_sum_monomial_mul_pow_eq_zero {s : ℕ} (T : Subalgebra κ R) (w : Fin s → R) (hw : ∀ i, w i ∈ T) (S a : R) (ha0 : a ≠ 0)
    (ha : a ∈ T) (hind : PowIndependent p w T.toSubring) (hgood : ∀ g, PowMulIsPolynomialIn T a S g)
    (htr : ∀ Q : R[X], (∀ k, Q.coeff k ∈ T) → Q.eval S = 0 → Q = 0)
    (c : (Fin (s + 1) → Fin p) → R)
    (hc : ∑ I, (∏ i, (Fin.cons S w : Fin (s + 1) → R) i ^ (I i : ℕ)) * c I ^ p = 0) : c = 0 := by
  classical
  choose N0 hN0 using fun I => exists_pow_mul_eq_eval_of_powMulIsPolynomialIn ha (hgood (c I))
  set M := Finset.univ.sup N0
  choose P hP he using fun I => hN0 I M (Finset.le_sup (Finset.mem_univ I))
  let Q : R[X] := ∑ l : Fin p, ∑ J : Fin s → Fin p, C (monomialProd w J) * X ^ (l : ℕ) * P (Fin.cons l J) ^ p
  have hlift : ∀ F : R[X], (∀ k, F.coeff k ∈ T) ↔ F ∈ lifts (algebraMap T R) := fun F => by
    rw [lifts_iff_coeff_lifts]
    refine forall_congr' fun k => ⟨fun h => ⟨⟨_, h⟩, rfl⟩, ?_⟩
    rintro ⟨t, ht⟩; rw [← ht]; exact t.2
  have hpmT : ∀ J : Fin s → Fin p, monomialProd w J ∈ T := fun J => T.prod_mem fun i _ => T.pow_mem (hw i) _
  have hQc : ∀ k, Q.coeff k ∈ T := by
    rw [hlift]
    refine Subsemiring.sum_mem _ fun l _ => Subsemiring.sum_mem _ fun J _ => ?_
    refine Subsemiring.mul_mem _ (Subsemiring.mul_mem _ ?_ (Subsemiring.pow_mem _ (X_mem_lifts _) _))
      (Subsemiring.pow_mem _ ((hlift _).1 (hP _)) _)
    exact C_mem_lifts (algebraMap T R) ⟨monomialProd w J, hpmT J⟩
  have hQe : Q.eval S = 0 := by
    have h1 : Q.eval S = a ^ (p * M) *
        ∑ I, (∏ i, (Fin.cons S w : Fin (s + 1) → R) i ^ (I i : ℕ)) * c I ^ p := by
      rw [Finset.mul_sum]
      have h2 : ∀ I, a ^ (p * M) * ((∏ i, (Fin.cons S w : Fin (s + 1) → R) i ^ (I i : ℕ)) * c I ^ p) =
          monomialProd (Fin.cons S w : Fin (s + 1) → R) I * ((P I).eval S) ^ p := fun I => by
        rw [← he I, monomialProd]; ring
      rw [Finset.sum_congr rfl fun I _ => h2 I, sum_eq_sum_sum_cons]
      simp only [Q, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, monomialProd_cons]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun J _ => ?_
      ring
    rw [h1, hc, mul_zero]
  have hQ0 : Q = 0 := htr Q hQc hQe
  have hcoef : ∀ I m, (P I).coeff m = 0 := by
    intro I m
    have h3 := coeff_sum_monomialProd_mul_X_pow_mul_pow w P (I 0) m
    rw [show (∑ l : Fin p, ∑ J : Fin s → Fin p, C (monomialProd w J) * X ^ (l : ℕ) * P (Fin.cons l J) ^ p) = Q
      from rfl, hQ0, coeff_zero] at h3
    have h4 := hind (fun J => (P (Fin.cons (I 0) J)).coeff m) (fun J => hP _ m) h3.symm
    have h5 := congrFun h4 (Fin.tail I)
    simpa [Fin.cons_self_tail] using h5
  funext I
  have h6 : P I = 0 := Polynomial.ext fun m => by rw [hcoef, coeff_zero]
  have h7 := he I
  rw [h6, eval_zero] at h7
  exact (mul_eq_zero.1 h7).resolve_left (pow_ne_zero _ ha0)

end
end Desingularization.PolydiscAutomorphisms.AdditiveGroupInvariants
