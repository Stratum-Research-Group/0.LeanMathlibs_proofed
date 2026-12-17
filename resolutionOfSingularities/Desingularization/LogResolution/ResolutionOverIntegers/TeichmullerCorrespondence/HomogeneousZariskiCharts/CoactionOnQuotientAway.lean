import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.GradedRingOfCoaction
import Mathlib.RingTheory.RingHom.Unramified
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.FinitePresentation
import Mathlib.RingTheory.Unramified.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.WeightedHomogeneousPresentation
import Mathlib.Algebra.MonoidAlgebra.MapDomain
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.GradedQuotientCoaction
open MvPolynomial AddMonoidAlgebra

universe u
variable {Λ : Type u} [CommRing Λ] {ι : Type} {M : Type} [AddCommGroup M] (w : ι → M) {c : ℕ}
  (f : Fin c → MvPolynomial ι Λ) (d : MvPolynomial ι Λ)

abbrev QuotientAway := Localization.Away (Ideal.Quotient.mk (Ideal.span (Set.range f)) d)

noncomputable def toQuotientAway : MvPolynomial ι Λ →+* QuotientAway f d :=
  (algebraMap (MvPolynomial ι Λ ⧸ Ideal.span (Set.range f)) (QuotientAway f d)).comp (Ideal.Quotient.mk _)

noncomputable def polynomialCoaction : MvPolynomial ι Λ →+* AddMonoidAlgebra (QuotientAway f d) M :=
  eval₂Hom ((singleZeroRingHom).comp ((toQuotientAway f d).comp C)) (fun i => single (w i) (toQuotientAway f d (X i)))

theorem prod_single {T : Type*} (t : Finset T) (m : T → M) (b : T → QuotientAway f d) :
    ∏ n ∈ t, (single (m n) (b n) : AddMonoidAlgebra (QuotientAway f d) M) = single (∑ n ∈ t, m n) (∏ n ∈ t, b n) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp; rfl
  | insert a t ha ih => rw [Finset.prod_insert ha, ih, single_mul_single, Finset.sum_insert ha, Finset.prod_insert ha]

theorem polynomialCoaction_monomial (s : ι →₀ ℕ) (r : Λ) :
    polynomialCoaction w f d (monomial s r) = single (Finsupp.weight w s) (toQuotientAway f d (monomial s r)) := by
  rw [polynomialCoaction, eval₂Hom_monomial, monomial_eq, map_mul, map_finsuppProd]
  simp only [RingHom.comp_apply, singleZeroRingHom_apply, single_pow, map_pow]
  rw [Finsupp.prod, prod_single]
  show single 0 (toQuotientAway f d (C r)) * _ = _
  rw [single_mul_single, zero_add, Finsupp.weight_apply, Finsupp.sum, Finsupp.prod]

theorem polynomialCoaction_of_isWeightedHomogeneous (a : MvPolynomial ι Λ) (e : M) (h : IsWeightedHomogeneous w a e) :
    polynomialCoaction w f d a = single e (toQuotientAway f d a) := by
  calc polynomialCoaction w f d a = ∑ s ∈ a.support, polynomialCoaction w f d (monomial s (coeff s a)) := by
        conv_lhs => rw [a.as_sum]
        rw [map_sum]
    _ = ∑ s ∈ a.support, singleAddHom e (toQuotientAway f d (monomial s (coeff s a))) :=
        Finset.sum_congr rfl fun s hs => by rw [polynomialCoaction_monomial, h (mem_support_iff.mp hs)]; rfl
    _ = single e (toQuotientAway f d a) := by rw [← map_sum, ← map_sum, ← a.as_sum]; rfl

theorem isUnit_single {R : Type*} [CommRing R] {e : M} {x : R} (hx : IsUnit x) :
    IsUnit (single e x : AddMonoidAlgebra R M) := by
  obtain ⟨u, rfl⟩ := hx
  exact isUnit_iff_exists_inv.2 ⟨single (-e) (↑u⁻¹ : R),
    by rw [single_mul_single, add_neg_cancel, Units.mul_inv]; rfl⟩

theorem toQuotientAway_apply_relation (i : Fin c) : toQuotientAway f d (f i) = 0 := by
  show algebraMap _ (QuotientAway f d) (Ideal.Quotient.mk (Ideal.span (Set.range f)) (f i)) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_range_self i)), map_zero]

theorem polynomialCoaction_eq_zero_of_mem_span (hf : ∀ i, ∃ e, IsWeightedHomogeneous w (f i) e) :
    ∀ a ∈ Ideal.span (Set.range f), polynomialCoaction w f d a = 0 := by
  intro a ha
  have : Ideal.span (Set.range f) ≤ RingHom.ker (polynomialCoaction w f d) := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨e, he⟩ := hf i
    rw [SetLike.mem_coe, RingHom.mem_ker, polynomialCoaction_of_isWeightedHomogeneous w f d _ e he, toQuotientAway_apply_relation, single_zero]
  exact this ha

noncomputable def quotientCoaction (hf : ∀ i, ∃ e, IsWeightedHomogeneous w (f i) e) :
    (MvPolynomial ι Λ ⧸ Ideal.span (Set.range f)) →+* AddMonoidAlgebra (QuotientAway f d) M :=
  Ideal.Quotient.lift _ (polynomialCoaction w f d) (polynomialCoaction_eq_zero_of_mem_span w f d hf)

theorem isUnit_quotientCoaction_mk (hf : ∀ i, ∃ e, IsWeightedHomogeneous w (f i) e) (e_d : M)
    (hd : IsWeightedHomogeneous w d e_d) :
    IsUnit (quotientCoaction w f d hf (Ideal.Quotient.mk (Ideal.span (Set.range f)) d)) := by
  rw [quotientCoaction, Ideal.Quotient.lift_mk, polynomialCoaction_of_isWeightedHomogeneous w f d d e_d hd]
  exact isUnit_single (IsLocalization.Away.algebraMap_isUnit (S := QuotientAway f d)
    (Ideal.Quotient.mk (Ideal.span (Set.range f)) d))

noncomputable def coaction (hf : ∀ i, ∃ e, IsWeightedHomogeneous w (f i) e) (e_d : M)
    (hd : IsWeightedHomogeneous w d e_d) : QuotientAway f d →+* AddMonoidAlgebra (QuotientAway f d) M :=
  IsLocalization.Away.lift _ (isUnit_quotientCoaction_mk w f d hf e_d hd)

theorem coaction_toQuotientAway (hf : ∀ i, ∃ e, IsWeightedHomogeneous w (f i) e) (e_d : M)
    (hd : IsWeightedHomogeneous w d e_d) (a : MvPolynomial ι Λ) :
    coaction w f d hf e_d hd (toQuotientAway f d a) = polynomialCoaction w f d a := by
  rw [toQuotientAway, RingHom.comp_apply, coaction, IsLocalization.Away.lift_eq, quotientCoaction, Ideal.Quotient.lift_mk]

theorem quotientAway_ringHom_ext {T : Type*} [Semiring T] {g h : QuotientAway f d →+* T}
    (hC : ∀ r, g (toQuotientAway f d (C r)) = h (toQuotientAway f d (C r))) (hX : ∀ i, g (toQuotientAway f d (X i)) = h (toQuotientAway f d (X i))) :
    g = h := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (Ideal.Quotient.mk (Ideal.span (Set.range f)) d))
  apply Ideal.Quotient.ringHom_ext
  exact MvPolynomial.ringHom_ext hC hX

theorem polynomialCoaction_C (r : Λ) : polynomialCoaction w f d (C r) = single 0 (toQuotientAway f d (C r)) := by
  rw [polynomialCoaction, eval₂Hom_C]; rfl

theorem polynomialCoaction_X (i : ι) : polynomialCoaction w f d (X i) = single (w i) (toQuotientAway f d (X i)) := by
  rw [polynomialCoaction, eval₂Hom_X']

variable (M) in
noncomputable def counit : AddMonoidAlgebra (QuotientAway f d) M →ₐ[QuotientAway f d] QuotientAway f d :=
  AddMonoidAlgebra.lift (QuotientAway f d) (QuotientAway f d) M 1

theorem counit_apply (y : AddMonoidAlgebra (QuotientAway f d) M) : counit M f d y = y.coeff.sum (fun _ a => a) := by
  rw [counit, AddMonoidAlgebra.lift_apply]; simp

theorem sum_coeff_coaction_eq (hf : ∀ i, ∃ e, IsWeightedHomogeneous w (f i) e) (e_d : M)
    (hd : IsWeightedHomogeneous w d e_d) (x : QuotientAway f d) :
    (coaction w f d hf e_d hd x).coeff.sum (fun _ a => a) = x := by
  rw [← counit_apply]
  have : (counit M f d).toRingHom.comp (coaction w f d hf e_d hd) = RingHom.id _ := by
    apply quotientAway_ringHom_ext
    · intro r; simp [coaction_toQuotientAway, polynomialCoaction_C, counit]
    · intro i; simp [coaction_toQuotientAway, polynomialCoaction_X, counit]
  exact RingHom.congr_fun this x

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.GradedQuotientCoaction
