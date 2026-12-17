import Desingularization.FunctorialResolution.FormalTubes.NewtonFamilies.Conditions
open Polynomial

universe u

namespace Desingularization.FunctorialResolution.FormalTubes.NewtonFamilies

open Desingularization.FunctorialResolution.FormalTubes

section

variable {k B A : Type u} [Field k] [CommRing B] [Algebra k B] [CommRing A] [Algebra k A] {F : GenericallySmoothFamily k B}

theorem exists_sub_mem_span_pow (E : EtaleCoordinateChart F A) (n : ℕ) (b : B) : ∃ a : A, b - E.restriction a ∈ Ideal.span {F.parameter ^ n} := by
  induction n generalizing b with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih b
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 ha
    obtain ⟨a', ha'⟩ := E.surjective_mod_parameter c
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 ha'
    refine ⟨a + E.parameter ^ n * a', Ideal.mem_span_singleton'.2 ⟨d, ?_⟩⟩
    rw [map_add, map_mul, map_pow, E.restriction_parameter]
    linear_combination hc + F.parameter ^ n * hd

theorem preimageIdeal_eq_comap (E : EtaleCoordinateChart F A) (n : ℕ) : E.vanishingIdeal n = Ideal.comap E.restriction (Ideal.span {F.parameter ^ n}) := rfl

noncomputable def preimageIdealQuotientEquiv (E : EtaleCoordinateChart F A) (n : ℕ) :
    (A ⧸ E.vanishingIdeal n) ≃ₐ[k] (B ⧸ Ideal.span {F.parameter ^ n}) :=
  AlgEquiv.ofBijective (Ideal.quotientMapₐ (Ideal.span {F.parameter ^ n}) E.restriction (preimageIdeal_eq_comap E n).le)
    ⟨Ideal.quotientMap_injective' (H := (preimageIdeal_eq_comap E n).le) (preimageIdeal_eq_comap E n).ge, by
      intro x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨a, ha⟩ := exists_sub_mem_span_pow E n b
      exact ⟨Ideal.Quotient.mk _ a, (Ideal.Quotient.eq.2 ha).symm⟩⟩

theorem preimageIdealQuotientEquiv_mk (E : EtaleCoordinateChart F A) (n : ℕ) (a : A) :
    preimageIdealQuotientEquiv E n (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (E.restriction a) := by
  rfl

noncomputable def truncatedFactorMap (E : EtaleCoordinateChart F A) {R : Type u} [CommRing R] [Algebra k R] (y₁ : A →ₐ[k] R)
    (hy : ∀ n, ∀ a ∈ E.vanishingIdeal n, y₁ a ∈ Ideal.span {y₁ E.parameter ^ n}) (n : ℕ) :
    B →ₐ[k] R ⧸ Ideal.span {y₁ E.parameter} ^ n :=
  ((Ideal.Quotient.liftₐ (E.vanishingIdeal n) ((Ideal.Quotient.mkₐ k (Ideal.span {y₁ E.parameter} ^ n)).comp y₁) (by
      intro a ha
      rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
        Ideal.span_singleton_pow]
      exact hy n a ha)).comp (preimageIdealQuotientEquiv E n).symm.toAlgHom).comp
    (Ideal.Quotient.mkₐ k (Ideal.span {F.parameter ^ n}))

theorem truncatedFactorMap_apply (E : EtaleCoordinateChart F A) {R : Type u} [CommRing R] [Algebra k R] (y₁ : A →ₐ[k] R)
    (hy : ∀ n, ∀ a ∈ E.vanishingIdeal n, y₁ a ∈ Ideal.span {y₁ E.parameter ^ n}) (n : ℕ) (b : B) (a : A)
    (hab : b - E.restriction a ∈ Ideal.span {F.parameter ^ n}) :
    truncatedFactorMap E y₁ hy n b = Ideal.Quotient.mk _ (y₁ a) := by
  have h1 : (preimageIdealQuotientEquiv E n).symm (Ideal.Quotient.mk _ b) = Ideal.Quotient.mk _ a := by
    rw [AlgEquiv.symm_apply_eq, preimageIdealQuotientEquiv_mk]
    exact Ideal.Quotient.eq.2 hab
  simp only [truncatedFactorMap, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.liftₐ_apply]
  erw [h1]
  rfl

theorem factors_through_of_adic_compatible : FactorsThroughOfAdicCompatible.{u} := by
  unfold FactorsThroughOfAdicCompatible
  intro k B A _ _ _ _ _ F E R _ _ y₁ hR hy
  haveI : IsAdicComplete (Ideal.span {y₁ E.parameter}) R := hR.2
  have hcompat : ∀ {m n : ℕ} (hle : m ≤ n),
      (Ideal.Quotient.factorₐ k (Ideal.pow_le_pow_right hle)).comp (truncatedFactorMap E y₁ hy n) =
        truncatedFactorMap E y₁ hy m := by
    intro m n hle
    ext b
    obtain ⟨a, ha⟩ := exists_sub_mem_span_pow E n b
    have ha' : b - E.restriction a ∈ Ideal.span {F.parameter ^ m} :=
      Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ hle) ha
    rw [AlgHom.comp_apply, truncatedFactorMap_apply E y₁ hy n b a ha,
      truncatedFactorMap_apply E y₁ hy m b a ha']
    rfl
  refine ⟨IsAdicComplete.liftAlgHom (Ideal.span {y₁ E.parameter}) (truncatedFactorMap E y₁ hy) hcompat, ?_⟩
  refine IsAdicComplete.algHom_ext (Ideal.span {y₁ E.parameter}) fun n => ?_
  rw [← AlgHom.comp_assoc, IsAdicComplete.mkₐ_comp_liftAlgHom]
  ext a
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
  exact truncatedFactorMap_apply E y₁ hy n _ a (by simp)

end

end Desingularization.FunctorialResolution.FormalTubes.NewtonFamilies
