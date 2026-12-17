import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.PrimeAndParameters
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.ChartRegularity
universe u

section
open Polynomial
variable {R : Type*} [CommRing R] (J : Ideal R)

theorem mem_map_C_sup_span_X_iff (f : R[X]) : f ∈ J.map C ⊔ Ideal.span {X} ↔ f.eval 0 ∈ J := by
  constructor
  · intro hf
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hf
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    rw [eval_add, eval_mul, eval_X, mul_zero, add_zero]
    rw [Ideal.mem_map_C_iff] at ha
    rw [← coeff_zero_eq_eval_zero]
    exact ha 0
  · intro hf
    have h1 : C (f.eval 0) ∈ J.map C := Ideal.mem_map_of_mem _ hf
    have h2 : f - C (f.eval 0) ∈ Ideal.span {(X : R[X])} :=
      Ideal.mem_span_singleton.2 (X_dvd_iff.2 (by simp [coeff_zero_eq_eval_zero]))
    have h3 : f = C (f.eval 0) + (f - C (f.eval 0)) := by ring
    rw [h3]
    exact Ideal.add_mem _ (Ideal.mem_sup_left h1) (Ideal.mem_sup_right h2)

theorem nonempty_quotient_map_C_sup_span_X_ringEquiv : Nonempty (R[X] ⧸ (J.map C ⊔ Ideal.span {X}) ≃+* R ⧸ J) := by
  have hs : Function.Surjective ((Ideal.Quotient.mk J).comp (evalRingHom (0 : R))) := by
    intro z
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨C r, by simp⟩
  have hk : RingHom.ker ((Ideal.Quotient.mk J).comp (evalRingHom (0 : R))) =
      J.map C ⊔ Ideal.span {X} := by
    ext f
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, mem_map_C_sup_span_X_iff,
      coe_evalRingHom]
  exact ⟨(Ideal.quotEquivOfEq hk.symm).trans (RingHom.quotientKerEquivOfSurjective hs)⟩
end

section
open MvPolynomial
variable {R : Type*} [CommRing R] {σ : Type*} (J : Ideal R)

theorem mem_map_C_of_C_mul_mem {c : R} (hc : ∀ d, c * d ∈ J → d ∈ J) (f : MvPolynomial σ R) (hf : C c * f ∈ J.map C) :
    f ∈ J.map C := by
  rw [MvPolynomial.mem_map_C_iff] at hf ⊢
  intro mm
  have h := hf mm
  rw [coeff_C_mul] at h
  exact hc _ h

theorem mem_map_C_of_X_mul_mem [DecidableEq σ] (i : σ) (f : MvPolynomial σ R) (hf : X i * f ∈ J.map C) : f ∈ J.map C := by
  rw [MvPolynomial.mem_map_C_iff] at hf ⊢
  intro mm
  have h := hf (mm + Finsupp.single i 1)
  rwa [coeff_X_mul', if_pos (by simp), add_tsub_cancel_right] at h
end

section
open MvPolynomial
variable {R : Type*} [CommRing R] {N : ℕ}

noncomputable def mvPolynomialEquivPolynomialCompl (j : Fin N) : MvPolynomial (Fin N) R ≃+* Polynomial (MvPolynomial {i // i ≠ j} R) :=
  ((renameEquiv R (Equiv.optionSubtypeNe j).symm).trans (optionEquivLeft R {i // i ≠ j})).toRingEquiv

theorem mvPolynomialEquivPolynomialCompl_X_self (j : Fin N) : mvPolynomialEquivPolynomialCompl (R := R) j (X j) = Polynomial.X := by
  show optionEquivLeft R _ (rename _ (X j)) = _
  rw [rename_X, Equiv.optionSubtypeNe_symm_self, optionEquivLeft_X_none]

theorem mvPolynomialEquivPolynomialCompl_C (j : Fin N) (a : R) : mvPolynomialEquivPolynomialCompl (R := R) j (C a) = Polynomial.C (C a) := by
  show optionEquivLeft R _ (rename _ (C a)) = _
  rw [rename_C, optionEquivLeft_C]

theorem ringEquiv_apply_mem_map_iff {P Q : Type*} [CommRing P] [CommRing Q] (E : P ≃+* Q) (I : Ideal P) (a : P) :
    E a ∈ I.map (E : P →+* Q) ↔ a ∈ I := by
  rw [Ideal.map_comap_of_equiv, Ideal.mem_comap]
  simp

theorem mvPolynomialEquivPolynomialCompl_map_sup_span_X (j : Fin N) (J : Ideal R) :
    (J.map (C : R →+* MvPolynomial (Fin N) R) ⊔ Ideal.span {X j}).map (mvPolynomialEquivPolynomialCompl (R := R) j : MvPolynomial (Fin N) R →+* Polynomial (MvPolynomial {i // i ≠ j} R)) =
      (J.map (C : R →+* MvPolynomial {i // i ≠ j} R)).map Polynomial.C ⊔ Ideal.span {Polynomial.X} := by
  rw [Ideal.map_sup, Ideal.map_map, Ideal.map_span, Set.image_singleton, Ideal.map_map]
  have h1 : (mvPolynomialEquivPolynomialCompl (R := R) j : MvPolynomial (Fin N) R →+* Polynomial (MvPolynomial {i // i ≠ j} R)).comp C =
      Polynomial.C.comp C := RingHom.ext fun a => by
    rw [RingHom.comp_apply, RingHom.comp_apply, RingEquiv.coe_toRingHom]
    exact mvPolynomialEquivPolynomialCompl_C j a
  rw [h1, RingEquiv.coe_toRingHom, mvPolynomialEquivPolynomialCompl_X_self]

theorem mvPolynomial_mem_map_C_sup_span_X_iff (j : Fin N) (J : Ideal R) (f : MvPolynomial (Fin N) R) :
    f ∈ J.map C ⊔ Ideal.span {X j} ↔ (mvPolynomialEquivPolynomialCompl j f).eval 0 ∈ J.map (C : R →+* MvPolynomial {i // i ≠ j} R) := by
  rw [← ringEquiv_apply_mem_map_iff (mvPolynomialEquivPolynomialCompl j), mvPolynomialEquivPolynomialCompl_map_sup_span_X, mem_map_C_sup_span_X_iff]

theorem mem_map_C_sup_span_X_of_C_mul_mem (j : Fin N) (J : Ideal R) {c : R} (hc : ∀ d, c * d ∈ J → d ∈ J) (f : MvPolynomial (Fin N) R)
    (hf : C c * f ∈ J.map C ⊔ Ideal.span {X j}) : f ∈ J.map C ⊔ Ideal.span {X j} := by
  rw [mvPolynomial_mem_map_C_sup_span_X_iff] at hf ⊢
  rw [map_mul, mvPolynomialEquivPolynomialCompl_C, Polynomial.eval_mul, Polynomial.eval_C] at hf
  exact mem_map_C_of_C_mul_mem J hc _ hf

theorem isRegularRing_quotient_map_C_sup_span_X (j : Fin N) (J : Ideal R) [IsRegularRing (R ⧸ J)] :
    IsRegularRing (MvPolynomial (Fin N) R ⧸ (J.map C ⊔ Ideal.span {X j})) := by
  have e1 := Ideal.quotientEquiv (J.map (C : R →+* MvPolynomial (Fin N) R) ⊔ Ideal.span {X j}) _ (mvPolynomialEquivPolynomialCompl j)
    (mvPolynomialEquivPolynomialCompl_map_sup_span_X j J).symm
  have e2 := (nonempty_quotient_map_C_sup_span_X_ringEquiv (J.map (C : R →+* MvPolynomial {i // i ≠ j} R))).some
  have e3 := (MvPolynomial.quotientEquivQuotientMvPolynomial (σ := {i // i ≠ j}) J).symm.toRingEquiv
  exact IsRegularRing.of_ringEquiv ((e1.trans e2).trans e3).symm
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.ChartRegularity
