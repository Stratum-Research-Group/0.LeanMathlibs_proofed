import Desingularization.MathlibCompat.PolynomialCoefficients
import Mathlib

universe u

namespace Foliation.Curves.LocalToGlobal

open MvPolynomial

theorem height_ker_constantCoeff (F : Type u) [Field F] : ∀ n : ℕ,
    (RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial (Fin n) F →+* F)).height = n := by
  intro n
  induction n with
  | zero =>
    have h : RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial (Fin 0) F →+* F) = ⊥ := by
      rw [RingHom.ker_eq_bot_iff_eq_zero]
      intro p hp
      have hp' : coeff 0 p = 0 := hp
      rw [MvPolynomial.eq_C_of_isEmpty p, hp', map_zero]
    rw [h]; simp
  | succ n ih =>
    let R := MvPolynomial (Fin n) F
    let e : MvPolynomial (Fin (n + 1)) F ≃+* Polynomial R := (MvPolynomial.finSuccEquiv F n).toRingEquiv
    let φ : Polynomial R →+* F := (MvPolynomial.constantCoeff).comp Polynomial.constantCoeff
    let P : Ideal (Polynomial R) := RingHom.ker φ
    have hM : RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial (Fin (n + 1)) F →+* F) = P.comap e := by
      ext x
      simp only [RingHom.mem_ker, Ideal.mem_comap]
      show coeff 0 x = 0 ↔ coeff 0 ((MvPolynomial.finSuccEquiv F n x).coeff 0) = 0
      rw [finSuccEquiv_coeff_coeff, Finsupp.cons_zero_zero]
    have hsurj : Function.Surjective φ := fun a => ⟨Polynomial.C (MvPolynomial.C a), by simp [φ]⟩
    haveI hPmax : P.IsMaximal := RingHom.ker_isMaximal_of_surjective φ hsurj
    haveI : P.LiesOver (RingHom.ker (MvPolynomial.constantCoeff : R →+* F)) := by
      constructor
      ext r
      simp only [Ideal.under, Ideal.mem_comap, RingHom.mem_ker, P, φ, RingHom.comp_apply]
      rw [Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
      simp
    have h1 := Polynomial.height_eq_height_add_one (RingHom.ker (MvPolynomial.constantCoeff : R →+* F)) P
    rw [hM, RingEquiv.height_comap, h1, ih]
    push_cast; rfl

end Foliation.Curves.LocalToGlobal
