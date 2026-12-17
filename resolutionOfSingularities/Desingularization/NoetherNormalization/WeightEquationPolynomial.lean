import Desingularization.NoetherNormalization.Homogenization

open Polynomial

namespace Desingularization.FiniteGeneration.WeightedIntegrality

variable {κ : Type*} [Field κ] {m : ℕ}

lemma isWeightedIntegral_mono {L : Type*} [CommRing L] [Algebra (MvPolynomial (Fin m) κ) L] {N N' : ℕ}
    (h : N ≤ N') {a : L}
    (ha : IsWeightedIntegral (κ := κ) (σ := Fin m) N a) : IsWeightedIntegral (κ := κ) (σ := Fin m) N' a := by
  obtain ⟨s, f, hf, heq⟩ := ha
  exact ⟨s, f, fun i => (hf i).trans (Nat.mul_le_mul_left _ h), heq⟩

noncomputable def weightEquationPolynomial {s : ℕ} (f : Fin s → MvPolynomial (Fin m) κ) :
    (MvPolynomial (Fin m) κ)[X] :=
  Polynomial.X ^ s + ∑ i : Fin s, Polynomial.C (f i) * Polynomial.X ^ (i : ℕ)

lemma monic_weightEquationPolynomial {s : ℕ} (f : Fin s → MvPolynomial (Fin m) κ) : (weightEquationPolynomial f).Monic :=
  Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt f)

lemma natDegree_weightEquationPolynomial {s : ℕ} (f : Fin s → MvPolynomial (Fin m) κ) :
    (weightEquationPolynomial f).natDegree = s := by
  have h := monic_weightEquationPolynomial f
  rw [weightEquationPolynomial] at h ⊢
  exact Polynomial.natDegree_eq_of_degree_eq_some (by
    rw [Polynomial.degree_add_eq_left_of_degree_lt (by
      rw [Polynomial.degree_X_pow]; exact Polynomial.degree_sum_fin_lt f), Polynomial.degree_X_pow])

lemma coeff_weightEquationPolynomial {s : ℕ} (f : Fin s → MvPolynomial (Fin m) κ) (i : ℕ) (hi : i < s) :
    (weightEquationPolynomial f).coeff i = f ⟨i, hi⟩ := by
  classical
  rw [weightEquationPolynomial, Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg hi.ne, zero_add,
    Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single ⟨i, hi⟩]
  · simp
  · intro j _ hj; rw [if_neg]; intro h; exact hj (Fin.ext h.symm)
  · simp

lemma isWeightedDegreeBounded_weightEquationPolynomial {N s : ℕ} (f : Fin s → MvPolynomial (Fin m) κ)
    (hf : ∀ i : Fin s, (f i).totalDegree ≤ (s - i) * N) :
    IsWeightedDegreeBounded N (weightEquationPolynomial f) := by
  intro i hi
  rw [natDegree_weightEquationPolynomial] at hi ⊢
  rcases hi.lt_or_eq with hi | rfl
  · rw [coeff_weightEquationPolynomial f i hi]
    have := hf ⟨i, hi⟩
    simp only at this
    rw [Nat.sub_mul] at this
    have := Nat.mul_le_mul_right N hi.le
    omega
  · have := (monic_weightEquationPolynomial f).coeff_natDegree
    rw [natDegree_weightEquationPolynomial] at this
    rw [this, MvPolynomial.totalDegree_one, zero_add]

lemma aeval_weightEquationPolynomial {L : Type*} [CommRing L] [Algebra (MvPolynomial (Fin m) κ) L] {s : ℕ}
    (f : Fin s → MvPolynomial (Fin m) κ) (a : L) :
    Polynomial.aeval a (weightEquationPolynomial f) = a ^ s + ∑ i, algebraMap _ L (f i) * a ^ (i : ℕ) := by
  simp [weightEquationPolynomial, map_sum]

lemma exists_isWeightedIntegral_of_isIntegral {L : Type*} [CommRing L] [Algebra (MvPolynomial (Fin m) κ) L] {b : L}
    (hb : IsIntegral (MvPolynomial (Fin m) κ) b) :
    ∃ M, IsWeightedIntegral (κ := κ) (σ := Fin m) M b := by
  classical
  obtain ⟨p, hp, hev⟩ := hb
  set s := p.natDegree
  refine ⟨(Finset.range s).sup fun i => (p.coeff i).totalDegree, s,
    fun i => p.coeff i, fun i => ?_, ?_⟩
  · have h1 : (p.coeff i).totalDegree ≤ (Finset.range s).sup fun i => (p.coeff i).totalDegree :=
      Finset.le_sup (f := fun i => (p.coeff i).totalDegree) (Finset.mem_range.2 i.2)
    refine h1.trans (Nat.le_mul_of_pos_left _ ?_)
    have := i.2; omega
  · rw [← Polynomial.aeval_def, Polynomial.aeval_eq_sum_range, Finset.sum_range_succ,
      hp.coeff_natDegree] at hev
    rw [← hev, add_comm, one_smul]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun i => algebraMap _ L (p.coeff i) * b ^ i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def]

end Desingularization.FiniteGeneration.WeightedIntegrality
