import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.TruncatedRings
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.PolynomialLifts
open IsLocalRing MvPolynomial

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.prod_pow_mem_span_pow {S : Type*} [CommRing S] {d : ℕ} (γ : Fin d → S) (α : Fin d →₀ ℕ) :
    (∏ i, γ i ^ α i) ∈ Ideal.span (Set.range γ) ^ α.degree := by
  rw [Ideal.mem_span_pow_iff_exists_isHomogeneous]
  refine ⟨monomial α 1, isHomogeneous_monomial _ rfl, ?_⟩
  rw [eval_monomial, one_mul, Finsupp.prod_fintype]
  intro i
  simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.eval_mem_span_pow {S : Type*} [CommRing S] {d : ℕ} (γ : Fin d → S) (F : MvPolynomial (Fin d) S) (n : ℕ)
    (h : ∀ α, coeff α F ≠ 0 → n ≤ α.degree) : eval γ F ∈ Ideal.span (Set.range γ) ^ n := by
  rw [eval_eq']
  refine Ideal.sum_mem _ fun α hα => Ideal.mul_mem_left _ _ ?_
  exact Ideal.pow_le_pow_right (h α (mem_support_iff.mp hα)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.prod_pow_mem_span_pow γ α)

section

variable (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [IsLocalRing R] [Algebra (ZMod p) R]
  [Algebra.FormallySmooth (ZMod p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.ResidueQuotient R)] {d : ℕ} (γ : Fin d → R)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.polynomialToTruncated (k : ℕ) : MvPolynomial (Fin d) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.ResidueQuotient R) →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.TruncatedRing R k :=
  eval₂Hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.coefficientSection p R k).toRingHom (fun i => Ideal.Quotient.mk _ (γ i))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.polynomialToTruncated_C (k : ℕ) (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.ResidueQuotient R) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.polynomialToTruncated p R γ k (C c) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.coefficientSection p R k c := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.polynomialToTruncated]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.polynomialToTruncated_X (k : ℕ) (i : Fin d) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.polynomialToTruncated p R γ k (X i) = Ideal.Quotient.mk _ (γ i) := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.polynomialToTruncated]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.truncationStep_polynomialToTruncated (k : ℕ) (P : MvPolynomial (Fin d) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.ResidueQuotient R)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.truncationStep p R k (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.polynomialToTruncated p R γ (k + 1) P) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.polynomialToTruncated p R γ k P := by
  have : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.truncationStep p R k : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.TruncatedRing R (k + 1) →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.TruncatedRing R k)).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.polynomialToTruncated p R γ (k + 1)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.polynomialToTruncated p R γ k := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.polynomialToTruncated_C, RingHom.coe_coe, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.truncationStep_coefficientSection]
    · intro i
      simp only [RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.polynomialToTruncated_X, RingHom.coe_coe, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.truncationStep_mk]
  exact RingHom.congr_fun this P

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.polynomialToTruncated_compat (k : ℕ) (P : MvPolynomial (Fin d) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.ResidueQuotient R)) (r : R)
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.polynomialToTruncated p R γ k P = Ideal.Quotient.mk _ r) : ∀ j ≤ k, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.polynomialToTruncated p R γ j P = Ideal.Quotient.mk _ r := by
  induction k with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := by omega
    exact h
  | succ k ih =>
    intro j hj
    rcases Nat.lt_or_ge j (k + 1) with hj' | hj'
    · apply ih _ _ (by omega)
      rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.truncationStep_polynomialToTruncated, h, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.truncationStep_mk]
    · obtain rfl : j = k + 1 := by omega
      exact h

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.liftPolynomial (k : ℕ) (P : MvPolynomial (Fin d) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.ResidueQuotient R)) : MvPolynomial (Fin d) R :=
  ∑ α ∈ P.support, monomial α (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.coefficientLift p R k (coeff α P))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.coeff_liftPolynomial (k : ℕ) (P : MvPolynomial (Fin d) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.ResidueQuotient R)) (β : Fin d →₀ ℕ) :
    coeff β (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.liftPolynomial p R k P) = if β ∈ P.support then _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.coefficientLift p R k (coeff β P) else 0 := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.liftPolynomial, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.mk_eval_liftPolynomial (k : ℕ) (P : MvPolynomial (Fin d) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.ResidueQuotient R)) :
    Ideal.Quotient.mk (maximalIdeal R ^ (k + 1)) (eval γ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.liftPolynomial p R k P)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.polynomialToTruncated p R γ k P := by
  conv_rhs => rw [P.as_sum]
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.liftPolynomial, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [eval_monomial, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.polynomialToTruncated, coe_eval₂Hom, eval₂_monomial, map_mul, Finsupp.prod, Finsupp.prod, map_prod, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.mk_coefficientLift]
  simp only [map_pow]
  rfl

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.PolynomialLifts
