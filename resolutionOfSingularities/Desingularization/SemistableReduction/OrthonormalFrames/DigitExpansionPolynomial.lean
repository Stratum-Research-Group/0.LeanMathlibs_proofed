import Desingularization.SemistableReduction.OrthonormalFrames.PowerProducts
open scoped NNReal

namespace Desingularization.SemistableReduction.AffinoidFrames.DigitExpansions
open MvPolynomial

variable {E : Type*} [NormedField E] [IsUltrametricDist E] {p : ℕ} [Fact p.Prime] [CharP E p]
variable {K' : Subfield E} {j m : ℕ} (u : Fin j → K') (w : Fin m → E)

noncomputable def exponentFinsupp {a : ℕ} (J : Fin m → Fin (p ^ a)) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun l => (J l : ℕ)

lemma exponentFinsupp_apply {a : ℕ} (J : Fin m → Fin (p ^ a)) (l : Fin m) : exponentFinsupp J l = J l := rfl

lemma eq_and_eq_of_exponentFinsupp_add_smul_eq {a : ℕ} {J J0 : Fin m → Fin (p ^ a)} {L L0 : Fin m →₀ ℕ}
    (h : exponentFinsupp J + p ^ a • L = exponentFinsupp J0 + p ^ a • L0) : J = J0 ∧ L = L0 := by
  have hl : ∀ l, (J l : ℕ) + p ^ a * L l = J0 l + p ^ a * L0 l := fun l => by
    have := DFunLike.congr_fun h l
    simpa [exponentFinsupp_apply] using this
  have hJ : ∀ l, (J l : ℕ) = J0 l := fun l => by
    have := congrArg (· % p ^ a) (hl l)
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (J l).2, Nat.mod_eq_of_lt (J0 l).2] using this
  refine ⟨funext fun l => Fin.ext (hJ l), Finsupp.ext fun l => ?_⟩
  have := hl l
  rw [hJ l] at this
  exact Nat.eq_of_mul_eq_mul_left (zero_lt_pow_char a) (Nat.add_left_cancel this)

variable {a : ℕ}
abbrev DigitIndex (j m p a : ℕ) := (Fin a → Fin j → Fin p) × (Fin m → Fin (p ^ a))

noncomputable def digitExpansionPolynomial (P : DigitIndex j m p a → MvPolynomial (Fin m) K') : MvPolynomial (Fin m) K' :=
  ∑ k : DigitIndex j m p a, ∑ L ∈ (P k).support,
    monomial (exponentFinsupp k.2 + p ^ a • L) (⟨digitMonomial u k.1, digitMonomial_mem u k.1⟩ * (P k).coeff L ^ (p ^ a))

lemma aeval_digitExpansionPolynomial (P : DigitIndex j m p a → MvPolynomial (Fin m) K') :
    aeval w (digitExpansionPolynomial u P) = ∑ k : DigitIndex j m p a, digitMonomial u k.1 * powerProduct w k.2 * (aeval w (P k)) ^ (p ^ a) := by
  rw [digitExpansionPolynomial, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_sum, aeval_eq_sum_coeff_mul_prod_pow, sum_pow_char_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [aeval_monomial_eq_mul_prod_pow]
  simp only [Subfield.coe_mul, SubmonoidClass.coe_pow, Finsupp.coe_add, Finsupp.coe_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, exponentFinsupp_apply, pow_add, Finset.prod_mul_distrib, powerProduct,
    mul_pow]
  rw [← Finset.prod_pow]
  simp only [← pow_mul, mul_comm (L _)]
  ring

lemma coeff_digitExpansionPolynomial (P : DigitIndex j m p a → MvPolynomial (Fin m) K') (J0 : Fin m → Fin (p ^ a))
    (L0 : Fin m →₀ ℕ) :
    (((digitExpansionPolynomial u P).coeff (exponentFinsupp J0 + p ^ a • L0) : K') : E) =
      ∑ D, digitMonomial u D * (((P (D, J0)).coeff L0 : K') : E) ^ (p ^ a) := by
  classical
  have key : (digitExpansionPolynomial u P).coeff (exponentFinsupp J0 + p ^ a • L0) =
      ∑ D, (⟨digitMonomial u D, digitMonomial_mem u D⟩ * (P (D, J0)).coeff L0 ^ (p ^ a) : K') := by
    rw [digitExpansionPolynomial, coeff_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [Finset.sum_eq_single J0]
    · rw [coeff_sum]
      simp only [coeff_monomial]
      rw [Finset.sum_eq_single L0]
      · simp
      · intro L _ hL; rw [if_neg]; intro h; exact hL (eq_and_eq_of_exponentFinsupp_add_smul_eq h).2
      · intro hL; rw [if_pos rfl, notMem_support_iff.1 hL, zero_pow (zero_lt_pow_char a).ne', mul_zero]
    · intro J _ hJ
      rw [coeff_sum]
      refine Finset.sum_eq_zero fun L _ => ?_
      rw [coeff_monomial, if_neg]; intro h; exact hJ (eq_and_eq_of_exponentFinsupp_add_smul_eq h).1
    · simp
  rw [key]; push_cast; rfl

end Desingularization.SemistableReduction.AffinoidFrames.DigitExpansions
