import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.PolynomialLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.TruncatedRings
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.TruncationSurjectivity
open IsLocalRing MvPolynomial

universe u

section

section

variable (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [IsLocalRing R] [Algebra (ZMod p) R]
  [Algebra.FormallySmooth (ZMod p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.ResidueQuotient R)] {d : ℕ} (γ : Fin d → R)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.polynomialToTruncated_eq_zero_of_low_coeff_zero (hγ : Ideal.span (Set.range γ) = maximalIdeal R) (k : ℕ) (P : MvPolynomial (Fin d) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.ResidueQuotient R))
    (h : ∀ α : Fin d →₀ ℕ, α.degree ≤ k → coeff α P = 0) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.polynomialToTruncated p R γ k P = 0 := by
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.mk_eval_liftPolynomial, Ideal.Quotient.eq_zero_iff_mem, ← hγ]
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.eval_mem_span_pow
  intro α hα
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.coeff_liftPolynomial] at hα
  by_contra hlt
  push_neg at hlt
  have h0 := h α (by omega)
  rw [if_neg (by rw [mem_support_iff, not_not]; exact h0)] at hα
  exact hα rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.low_coeff_eq_zero_of_polynomialToTruncated_eq_zero (hγ : Ideal.span (Set.range γ) = maximalIdeal R)
    (hQR : ∀ (n : ℕ) (F : MvPolynomial (Fin d) R), F.IsHomogeneous n → eval γ F ∈ maximalIdeal R ^ (n + 1) →
      ∀ α, coeff α F ∈ maximalIdeal R)
    (k : ℕ) (P : MvPolynomial (Fin d) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.ResidueQuotient R)) (h0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.polynomialToTruncated p R γ k P = 0) :
    ∀ α : Fin d →₀ ℕ, α.degree ≤ k → coeff α P = 0 := by
  suffices H : ∀ j, j ≤ k → ∀ α : Fin d →₀ ℕ, α.degree = j → coeff α P = 0 from fun α hα => H _ hα α rfl
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj α hα
  by_contra hne
  set G := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.liftPolynomial p R k P with hG
  have hGc : ∀ β, coeff β G = if β ∈ P.support then _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.coefficientLift p R k (coeff β P) else 0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.coeff_liftPolynomial p R k P
  have hev : eval γ G ∈ maximalIdeal R ^ (k + 1) := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, hG, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.mk_eval_liftPolynomial, h0]
  set H := homogeneousComponent j G with hH
  have hrest : eval γ (G - H) ∈ maximalIdeal R ^ (j + 1) := by
    rw [← hγ]
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.eval_mem_span_pow
    intro β hβ
    rw [AddMonoidAlgebra.coeff_sub_apply, hH, coeff_homogeneousComponent] at hβ
    by_cases hb : β.degree = j
    · simp [hb] at hβ
    · rw [if_neg hb, sub_zero, hGc] at hβ
      by_contra hlt
      push_neg at hlt
      have hlt' : β.degree < j := by omega
      have hz := ih _ hlt' (by omega) β rfl
      rw [if_neg (by rw [mem_support_iff, not_not]; exact hz)] at hβ
      exact hβ rfl
  have hHm : eval γ H ∈ maximalIdeal R ^ (j + 1) := by
    have e : eval γ H = eval γ G - eval γ (G - H) := by rw [map_sub]; ring
    rw [e]
    exact Ideal.sub_mem _ (Ideal.pow_le_pow_right (by omega) hev) hrest
  have hc := hQR j H (homogeneousComponent_isHomogeneous j G) hHm α
  rw [hH, coeff_homogeneousComponent, if_pos hα, hGc, if_pos (mem_support_iff.mpr hne)] at hc
  apply hne
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.residue_coefficientLift p R k (coeff α P)]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hc

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.polynomialToTruncated_surjective (hγ : Ideal.span (Set.range γ) = maximalIdeal R) (k : ℕ) : Function.Surjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.polynomialToTruncated p R γ k) := by
  let S : Subring R := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.polynomialToTruncated p R γ k).range.comap (Ideal.Quotient.mk (maximalIdeal R ^ (k + 1)))
  have hmemS : ∀ r, r ∈ S ↔ ∃ P, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.polynomialToTruncated p R γ k P = Ideal.Quotient.mk _ r := fun r => by
    simp [S, RingHom.mem_range]
  have hL : ∀ c, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.coefficientLift p R k c ∈ S := fun c => (hmemS _).2 ⟨C c, by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.polynomialToTruncated_C, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.mk_coefficientLift]⟩
  have hγS : ∀ i, γ i ∈ S := fun i => (hmemS _).2 ⟨X i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.polynomialToTruncated_X p R γ k i⟩
  have step : ∀ j, ((maximalIdeal R ^ (j + 1) : Ideal R) : Set R) ⊆ S →
      ((maximalIdeal R ^ j : Ideal R) : Set R) ⊆ S := by
    intro j hj x hx
    rw [SetLike.mem_coe, ← hγ, Ideal.mem_span_pow_iff_exists_isHomogeneous] at hx
    obtain ⟨F, hF, rfl⟩ := hx
    rw [eval_eq']
    refine Subring.sum_mem _ fun α hα => ?_
    have hdeg : α.degree = j := by
      rw [Finsupp.degree_eq_weight_one]
      exact hF (mem_support_iff.mp hα)
    have hmon : (∏ i, γ i ^ α i) ∈ maximalIdeal R ^ j := by
      rw [← hγ, ← hdeg]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.prod_pow_mem_span_pow γ α
    have hsplit : coeff α F * ∏ i, γ i ^ α i =
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.coefficientLift p R k (Ideal.Quotient.mk _ (coeff α F)) * ∏ i, γ i ^ α i +
          (coeff α F - _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.coefficientLift p R k (Ideal.Quotient.mk _ (coeff α F))) * ∏ i, γ i ^ α i := by ring
    rw [hsplit]
    refine Subring.add_mem _ (Subring.mul_mem _ (hL _) (Subring.prod_mem _ fun i _ => Subring.pow_mem _ (hγS i) _))
      (hj ?_)
    rw [SetLike.mem_coe, pow_succ']
    exact Ideal.mul_mem_mul (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.sub_coefficientLift_mem p R k _) hmon
  have base : ((maximalIdeal R ^ (k + 1) : Ideal R) : Set R) ⊆ S := fun x hx =>
    (hmemS x).2 ⟨0, by rw [map_zero, eq_comm, Ideal.Quotient.eq_zero_iff_mem]; exact hx⟩
  have all : ∀ t, ((maximalIdeal R ^ (k + 1 - t) : Ideal R) : Set R) ⊆ S := by
    intro t
    induction t with
    | zero => simpa using base
    | succ t ih =>
      by_cases ht : t < k + 1
      · have e : k + 1 - t = (k + 1 - (t + 1)) + 1 := by omega
        rw [e] at ih
        exact step _ ih
      · have e : k + 1 - (t + 1) = k + 1 - t := by omega
        rw [e]
        exact ih
  intro y
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hr : r ∈ ((maximalIdeal R ^ (k + 1 - (k + 1)) : Ideal R) : Set R) := by simp
  exact (hmemS r).1 (all (k + 1) hr)

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.TruncationSurjectivity
