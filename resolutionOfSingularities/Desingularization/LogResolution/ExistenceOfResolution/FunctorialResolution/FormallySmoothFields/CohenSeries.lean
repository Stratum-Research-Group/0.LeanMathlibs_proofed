import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.PolynomialLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.TruncatedRings
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.TruncationSurjectivity
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.CohenSeries
open IsLocalRing MvPolynomial

universe u

section

section

variable (p : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [IsLocalRing R] [Algebra (ZMod p) R]
  [Algebra.FormallySmooth (ZMod p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.ResidueQuotient R)] {d : ℕ} (γ : Fin d → R)
  (hγ : Ideal.span (Set.range γ) = maximalIdeal R)
  (hQR : ∀ (n : ℕ) (F : MvPolynomial (Fin d) R), F.IsHomogeneous n → eval γ F ∈ maximalIdeal R ^ (n + 1) →
      ∀ α, coeff α F ∈ maximalIdeal R)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.truncatedPreimage (k : ℕ) (r : R) : MvPolynomial (Fin d) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.ResidueQuotient R) :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.polynomialToTruncated_surjective p R γ hγ k (Ideal.Quotient.mk _ r)).choose

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.polynomialToTruncated_truncatedPreimage (k : ℕ) (r : R) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.polynomialToTruncated p R γ k (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.truncatedPreimage p R γ hγ k r) = Ideal.Quotient.mk _ r :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.polynomialToTruncated_surjective p R γ hγ k (Ideal.Quotient.mk _ r)).choose_spec

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.cohenSeries (r : R) : MvPowerSeries (Fin d) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.ResidueQuotient R) := fun α => coeff α (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.truncatedPreimage p R γ hγ α.degree r)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.coeff_cohenSeries (r : R) (α : Fin d →₀ ℕ) :
    MvPowerSeries.coeff α (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.cohenSeries p R γ hγ r) = coeff α (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.truncatedPreimage p R γ hγ α.degree r) := rfl

include hQR in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.coeff_cohenSeries_eq (k : ℕ) (P : MvPolynomial (Fin d) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.ResidueQuotient R)) (r : R) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.polynomialToTruncated p R γ k P = Ideal.Quotient.mk _ r)
    (α : Fin d →₀ ℕ) (hα : α.degree ≤ k) : MvPowerSeries.coeff α (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.cohenSeries p R γ hγ r) = coeff α P := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.coeff_cohenSeries]
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.polynomialToTruncated_compat p R γ k P r h _ hα
  have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.polynomialToTruncated_truncatedPreimage p R γ hγ α.degree r
  have h3 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.polynomialToTruncated p R γ α.degree (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.truncatedPreimage p R γ hγ α.degree r - P) = 0 := by rw [map_sub, h1, h2, sub_self]
  have h4 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.low_coeff_eq_zero_of_polynomialToTruncated_eq_zero p R γ hγ hQR _ _ h3 α le_rfl
  rw [AddMonoidAlgebra.coeff_sub_apply, sub_eq_zero] at h4
  exact h4

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.degree_le_of_mem_antidiagonal {α : Fin d →₀ ℕ} {x : (Fin d →₀ ℕ) × (Fin d →₀ ℕ)}
    (hx : x ∈ Finset.HasAntidiagonal.antidiagonal α) : x.1.degree ≤ α.degree ∧ x.2.degree ≤ α.degree := by
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [← hx, map_add]
  omega

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.cohenMap : R →+* MvPowerSeries (Fin d) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.ResidueQuotient R) where
  toFun := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.cohenSeries p R γ hγ
  map_one' := by
    ext α
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.coeff_cohenSeries_eq p R γ hγ hQR α.degree 1 1 (by rw [map_one, map_one]) α le_rfl]
    by_cases h : α = 0
    · subst h; simp
    · rw [MvPolynomial.coeff_one, MvPowerSeries.coeff_one, if_neg (Ne.symm h), if_neg h]
  map_mul' := by
    intro r r'
    ext α
    set P := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.truncatedPreimage p R γ hγ α.degree r
    set P' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.truncatedPreimage p R γ hγ α.degree r'
    have hP := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.polynomialToTruncated_truncatedPreimage p R γ hγ α.degree r
    have hP' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.polynomialToTruncated_truncatedPreimage p R γ hγ α.degree r'
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.coeff_cohenSeries_eq p R γ hγ hQR α.degree (P * P') (r * r') (by rw [map_mul, map_mul, hP, hP']) α le_rfl,
      MvPolynomial.coeff_mul, MvPowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨h1, h2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.degree_le_of_mem_antidiagonal hx
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.coeff_cohenSeries_eq p R γ hγ hQR α.degree P r hP x.1 h1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.coeff_cohenSeries_eq p R γ hγ hQR α.degree P' r' hP' x.2 h2]
  map_zero' := by
    ext α
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.coeff_cohenSeries_eq p R γ hγ hQR α.degree 0 0 (by rw [map_zero, map_zero]) α le_rfl]
    simp
  map_add' := by
    intro r r'
    ext α
    set P := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.truncatedPreimage p R γ hγ α.degree r
    set P' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.truncatedPreimage p R γ hγ α.degree r'
    have hP := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.polynomialToTruncated_truncatedPreimage p R γ hγ α.degree r
    have hP' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.polynomialToTruncated_truncatedPreimage p R γ hγ α.degree r'
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.coeff_cohenSeries_eq p R γ hγ hQR α.degree (P + P') (r + r') (by rw [map_add, map_add, hP, hP']) α le_rfl,
      (MvPowerSeries.coeff α).map_add, MvPolynomial.coeff_add_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.coeff_cohenSeries_eq p R γ hγ hQR α.degree P r hP α le_rfl,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.coeff_cohenSeries_eq p R γ hγ hQR α.degree P' r' hP' α le_rfl]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.coeff_cohenMap (r : R) (α : Fin d →₀ ℕ) :
    MvPowerSeries.coeff α (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.cohenMap p R γ hγ hQR r) = MvPowerSeries.coeff α (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.cohenSeries p R γ hγ r) := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.truncatedToResidue_polynomialToTruncated (hγm : ∀ i, γ i ∈ maximalIdeal R) (k : ℕ) (P : MvPolynomial (Fin d) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.ResidueQuotient R)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.truncatedToResidue p R k (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.polynomialToTruncated p R γ k P) = MvPolynomial.constantCoeff P := by
  have : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.truncatedToResidue p R k : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.TruncatedRing R k →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.ResidueQuotient R)).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.polynomialToTruncated p R γ k) = MvPolynomial.constantCoeff := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.polynomialToTruncated_C, RingHom.coe_coe, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.truncatedToResidue_coefficientSection, constantCoeff_C]
    · intro i
      simp only [RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.polynomialToTruncated_X, RingHom.coe_coe, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.truncatedToResidue_mk, constantCoeff_X]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hγm i)
  exact RingHom.congr_fun this P

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.constantCoeff_cohenMap (hγm : ∀ i, γ i ∈ maximalIdeal R) (r : R) :
    MvPowerSeries.constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.cohenMap p R γ hγ hQR r) = Ideal.Quotient.mk (maximalIdeal R) r := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.coeff_cohenMap,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.coeff_cohenSeries_eq p R γ hγ hQR 0 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.truncatedPreimage p R γ hγ 0 r) r (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.polynomialToTruncated_truncatedPreimage p R γ hγ 0 r) 0 (by simp),
    ← MvPolynomial.constantCoeff_eq, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.truncatedToResidue_polynomialToTruncated p R γ hγm, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.polynomialToTruncated_truncatedPreimage, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.truncatedToResidue_mk]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.isLocalHom_cohenMap (hγm : ∀ i, γ i ∈ maximalIdeal R) : IsLocalHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.cohenMap p R γ hγ hQR) := by
  refine ⟨fun r hr => ?_⟩
  have h1 := hr.map (MvPowerSeries.constantCoeff (R := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.ResidueQuotient R) (σ := Fin d))
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.constantCoeff_cohenMap p R γ hγ hQR hγm] at h1
  by_contra hu
  have hm : r ∈ maximalIdeal R := (mem_maximalIdeal r).mpr (mem_nonunits_iff.mpr hu)
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hm] at h1
  exact not_isUnit_zero h1

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FormallySmoothFields.CohenSeries
