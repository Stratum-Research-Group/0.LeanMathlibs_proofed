import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.CoefficientDerivations
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift

open MvPolynomial

universe u

variable {Λ : Type u} [CommRing Λ]

noncomputable def differentialCoordinates {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (N : ℕ) : Fin (e + m + N) → MvPolynomial (Fin N) Λ :=
  Fin.append (fun j => C (Fin.append s t j)) (fun j => X j)

theorem coordinatesModP_eq (p : ℕ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (N : ℕ) (i : Fin (e + m + N)) :
    coordinatesModP p s t N i = Ideal.Quotient.mk _ (differentialCoordinates s t N i) := rfl

theorem castAdd_ne_natAdd {a b : ℕ} (i : Fin a) (j : Fin b) : Fin.castAdd b i ≠ Fin.natAdd a j := by
  intro h
  have := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at this
  omega

noncomputable abbrev polynomialModPMk (Λ : Type u) [CommRing Λ] (p N : ℕ) : MvPolynomial (Fin N) Λ →+* PolynomialModP Λ p N := Ideal.Quotient.mk _

theorem derivativeRowDerivation_differentialCoordinates {e m N : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (D : Fin (e + m) → Derivation ℤ Λ Λ)
    (hD : IsDualToCoordinates s t D) (i j : Fin (e + m + N)) :
    derivativeRowDerivation D i (differentialCoordinates s t N j) = if i = j then 1 else 0 := by
  rw [derivativeRowDerivation_apply]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp only [derivativeRow, differentialCoordinates, Fin.append_left, coeffDerivative_C, hD i j, Fin.castAdd_inj]
    split_ifs <;> simp
  · simp only [derivativeRow, differentialCoordinates, Fin.append_left, Fin.append_right, coeffDerivative_X]
    rw [if_neg (fun h => by exact absurd h (castAdd_ne_natAdd _ _))]
  · simp only [derivativeRow, differentialCoordinates, Fin.append_left, Fin.append_right, pderiv_C]
    rw [if_neg (fun h => by exact absurd h.symm (castAdd_ne_natAdd _ _))]
  · simp only [derivativeRow, differentialCoordinates, Fin.append_right, pderiv_X, Fin.natAdd_inj]
    by_cases h : i = j
    · subst h; simp
    · rw [if_neg h, Pi.single_apply, if_neg (Ne.symm h)]

section
variable (p : ℕ) {e m N : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (D : Fin (e + m) → Derivation ℤ Λ Λ)
  {k : Type*} [CommRing k] [Algebra k (PolynomialModP Λ p N)] {M : Type*} [AddCommGroup M] [Module (PolynomialModP Λ p N) M]
  [Module k M] [IsScalarTower k (PolynomialModP Λ p N) M] (δ : Derivation k (PolynomialModP Λ p N) M)

def HasDifferentialExpansion (g : MvPolynomial (Fin N) Λ) : Prop :=
  δ (polynomialModPMk Λ p N g) = ∑ i, polynomialModPMk Λ p N (derivativeRowDerivation D i g) • δ (coordinatesModP p s t N i)

variable {p s t D δ}

theorem hasDifferentialExpansion_add {f g : MvPolynomial (Fin N) Λ} (hf : HasDifferentialExpansion p s t D δ f) (hg : HasDifferentialExpansion p s t D δ g) :
    HasDifferentialExpansion p s t D δ (f + g) := by
  unfold HasDifferentialExpansion at *
  simp only [map_add, add_smul, Finset.sum_add_distrib, hf, hg]

theorem hasDifferentialExpansion_mul {f g : MvPolynomial (Fin N) Λ} (hf : HasDifferentialExpansion p s t D δ f) (hg : HasDifferentialExpansion p s t D δ g) :
    HasDifferentialExpansion p s t D δ (f * g) := by
  unfold HasDifferentialExpansion at *
  simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, add_smul, mul_smul, Finset.sum_add_distrib,
    ← Finset.smul_sum, hf, hg]

theorem polynomialModPMk_natCast_mul (x : MvPolynomial (Fin N) Λ) : polynomialModPMk Λ p N ((p : MvPolynomial (Fin N) Λ) * x) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))

theorem hasDifferentialExpansion_natCast_mul (g : MvPolynomial (Fin N) Λ) : HasDifferentialExpansion p s t D δ ((p : MvPolynomial (Fin N) Λ) * g) := by
  unfold HasDifferentialExpansion
  rw [polynomialModPMk_natCast_mul, map_zero]
  symm
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [show derivativeRowDerivation D i ((p : MvPolynomial (Fin N) Λ) * g) = (p : MvPolynomial (Fin N) Λ) * derivativeRowDerivation D i g by
    rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul], polynomialModPMk_natCast_mul, zero_smul]

theorem hasDifferentialExpansion_zero : HasDifferentialExpansion p s t D δ 0 := by
  unfold HasDifferentialExpansion; simp

theorem hasDifferentialExpansion_one : HasDifferentialExpansion p s t D δ 1 := by
  unfold HasDifferentialExpansion; simp

theorem hasDifferentialExpansion_pow_char [Fact p.Prime] (g : MvPolynomial (Fin N) Λ) : HasDifferentialExpansion p s t D δ (g ^ p) := by
  unfold HasDifferentialExpansion
  have hp0 : ((p : ℕ) : PolynomialModP Λ p N) = 0 := by
    simpa using polynomialModPMk_natCast_mul (Λ := Λ) (p := p) (N := N) 1
  rw [map_pow, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul (PolynomialModP Λ p N), hp0, zero_smul]
  symm
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, polynomialModPMk_natCast_mul, zero_smul]

theorem hasDifferentialExpansion_differentialCoordinates (hD : IsDualToCoordinates s t D) (j : Fin (e + m + N)) : HasDifferentialExpansion p s t D δ (differentialCoordinates s t N j) := by
  unfold HasDifferentialExpansion
  simp only [derivativeRowDerivation_differentialCoordinates s t D hD]
  rw [Finset.sum_eq_single j (fun i _ hi => by rw [if_neg hi, map_zero, zero_smul]) (by simp), if_pos rfl, map_one,
    one_smul]
  rfl

theorem hasDifferentialExpansion_prod {ι : Type*} (S : Finset ι) (f : ι → MvPolynomial (Fin N) Λ) (hf : ∀ i ∈ S, HasDifferentialExpansion p s t D δ (f i)) :
    HasDifferentialExpansion p s t D δ (∏ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hasDifferentialExpansion_one
  | insert a S ha ih =>
    rw [Finset.prod_insert ha]
    exact hasDifferentialExpansion_mul (hf a (Finset.mem_insert_self a S)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem hasDifferentialExpansion_sum {ι : Type*} (S : Finset ι) (f : ι → MvPolynomial (Fin N) Λ) (hf : ∀ i ∈ S, HasDifferentialExpansion p s t D δ (f i)) :
    HasDifferentialExpansion p s t D δ (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hasDifferentialExpansion_zero
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact hasDifferentialExpansion_add (hf a (Finset.mem_insert_self a S)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem hasDifferentialExpansion_pow {g : MvPolynomial (Fin N) Λ} {n : ℕ} (hg : HasDifferentialExpansion p s t D δ g) : HasDifferentialExpansion p s t D δ (g ^ n) := by
  induction n with
  | zero => simpa using hasDifferentialExpansion_one
  | succ n ih => rw [pow_succ]; exact hasDifferentialExpansion_mul ih hg

theorem hasDifferentialExpansion_C [Fact p.Prime] (hD : IsDualToCoordinates s t D) (a : Λ) (c : (Fin (e + m) → Fin p) → Λ) (x : Λ)
    (ha : a = ∑ α, c α ^ p * NilpotentLifting.monomial (Fin.append s t) α + p * x) : HasDifferentialExpansion p s t D δ (C a) := by
  have hC : C a = ∑ α, C (c α) ^ p * ∏ i, differentialCoordinates s t N (Fin.castAdd N i) ^ (α i : ℕ) +
      (p : MvPolynomial (Fin N) Λ) * C x := by
    rw [ha]
    simp only [map_add, map_sum, map_mul, map_pow, map_natCast, NilpotentLifting.monomial, map_prod, differentialCoordinates, Fin.append_left]
  rw [hC]
  refine hasDifferentialExpansion_add (hasDifferentialExpansion_sum _ _ fun α _ => hasDifferentialExpansion_mul (hasDifferentialExpansion_pow_char _) (hasDifferentialExpansion_prod _ _ fun i _ => ?_)) (hasDifferentialExpansion_natCast_mul _)
  exact hasDifferentialExpansion_pow (hasDifferentialExpansion_differentialCoordinates hD _)

theorem hasDifferentialExpansion_of_isDualToCoordinates [Fact p.Prime] (hD : IsDualToCoordinates s t D)
    (hex : ∀ a : Λ, ∃ c : (Fin (e + m) → Fin p) → Λ, ∃ x : Λ, a = ∑ α, c α ^ p * NilpotentLifting.monomial (Fin.append s t) α + p * x)
    (g : MvPolynomial (Fin N) Λ) : HasDifferentialExpansion p s t D δ g := by
  induction g using MvPolynomial.induction_on with
  | C a => obtain ⟨c, x, h⟩ := hex a; exact hasDifferentialExpansion_C hD a c x h
  | add f g hf hg => exact hasDifferentialExpansion_add hf hg
  | mul_X f j hf =>
    refine hasDifferentialExpansion_mul hf ?_
    have := hasDifferentialExpansion_differentialCoordinates (p := p) (δ := δ) hD (Fin.natAdd (e + m) j)
    simpa [differentialCoordinates, Fin.append_right] using this

end

theorem exists_pow_mul_monomial_expansion (p : ℕ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ)
    (h : IsPBasisOfRing p (fun i => Ideal.Quotient.mk (Ideal.span {(p : Λ)}) (Fin.append s t i))) (a : Λ) :
    ∃ c : (Fin (e + m) → Fin p) → Λ, ∃ x : Λ, a = ∑ α, c α ^ p * NilpotentLifting.monomial (Fin.append s t) α + p * x := by
  obtain ⟨c, hc, -⟩ := h (Ideal.Quotient.mk _ a)
  choose c' hc' using fun α => Ideal.Quotient.mk_surjective (c α)
  have hmem : a - ∑ α, c' α ^ p * NilpotentLifting.monomial (Fin.append s t) α ∈ Ideal.span {(p : Λ)} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hc, map_sum, sub_eq_zero]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [map_mul, map_pow, hc', NilpotentLifting.monomial, map_prod]
  obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.1 hmem
  exact ⟨c', x, by rw [mul_comm]; linear_combination -hx⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
