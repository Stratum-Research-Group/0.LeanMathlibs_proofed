import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.EtaleCoordinateMaps
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.JacobianCriterion.JacobianCriterion
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.Perturbations
open MvPolynomial

universe u

section

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.selectedVariableInt (xs : Finset (Fin n)) (i : Fin n) : MvPolynomial (Fin n) ℤ := if i ∈ xs then X i else 1

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.monomialInt (γ : Fin n → ℕ) : MvPolynomial (Fin n) ℤ := ∏ l, X l ^ γ l

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.scaledMonomialInt (xs : Finset (Fin n)) (γ : Fin n → ℕ) (i : Fin n) : MvPolynomial (Fin n) ℤ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.selectedVariableInt xs i * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.monomialInt γ

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.reduceModP (q : MvPolynomial (Fin n) ℤ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrimeULift.{u} p n := ULift.up (Ideal.Quotient.mk _ q)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.natCast_p_eq_zero_modP : ((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrimeULift.{u} p n) = 0 := by
  apply ULift.down_injective
  show ((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrime p n) = 0
  rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : MvPolynomial (Fin n) ℤ)}))]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.liftModP {T : Type*} [CommRing T] (hp : ((p : ℕ) : T) = 0) (y : Fin n → T) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrimeULift.{u} p n →+* T :=
  (Ideal.Quotient.lift _ (eval₂Hom (Int.castRingHom T) y) (by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 ha
    rw [map_mul, map_natCast, hp, zero_mul])).comp ULift.ringEquiv.toRingHom

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.liftModP_reduceModP {T : Type*} [CommRing T] (hp : ((p : ℕ) : T) = 0) (y : Fin n → T) (q : MvPolynomial (Fin n) ℤ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.liftModP (p := p) hp y (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.reduceModP q) = eval₂ (Int.castRingHom T) y q := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ringHom_mvPolynomial_int_eq_eval₂ {T : Type*} [CommRing T] (f : MvPolynomial (Fin n) ℤ →+* T) (q : MvPolynomial (Fin n) ℤ) :
    f q = eval₂ (Int.castRingHom T) (fun j => f (X j)) q := by
  have : f = eval₂Hom (Int.castRingHom T) (fun j => f (X j)) :=
    MvPolynomial.ringHom_ext (fun r => (eq_intCast (f.comp C) r).trans
      (eq_intCast ((eval₂Hom (Int.castRingHom T) (fun j => f (X j))).comp C) r).symm) (fun j => by simp)
  exact congrArg (fun φ : MvPolynomial (Fin n) ℤ →+* T => φ q) this

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.uliftModPHom : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrime p n →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrimeULift.{u} p n := (ULift.ringEquiv : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrimeULift.{u} p n ≃+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrime p n).symm.toRingHom

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.mvPolynomialIntToModP : MvPolynomial (Fin n) ℤ →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrime p n := Ideal.Quotient.mk _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.modP_ringHom_ext {T : Type*} [CommRing T] (f g : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrimeULift.{u} p n →+* T) (h : ∀ i, f (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.reduceModP (X i)) = g (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.reduceModP (X i))) : f = g := by
  have h' : f.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.uliftModPHom (p := p) (n := n)) = g.comp _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.uliftModPHom := by
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro r
      exact (eq_intCast (((f.comp _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.uliftModPHom).comp _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.mvPolynomialIntToModP).comp C) r).trans
        (eq_intCast (((g.comp _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.uliftModPHom).comp _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.mvPolynomialIntToModP).comp C) r).symm
    · intro i
      exact h i
  ext x
  exact congrArg (fun φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrime p n →+* T => φ x.down) h'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.map_reduceModP_eq_eval₂ {T : Type*} [CommRing T] (f : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrimeULift.{u} p n →+* T) (q : MvPolynomial (Fin n) ℤ) :
    f (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.reduceModP q) = eval₂ (Int.castRingHom T) (fun j => f (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.reduceModP (X j))) q :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ringHom_mvPolynomial_int_eq_eval₂ ((f.comp _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.uliftModPHom).comp _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.mvPolynomialIntToModP) q

abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.DoublePolynomialRing (p n : ℕ) : Type u := MvPolynomial (Fin n) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrimeULift.{u} p n)

abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.DoublePolynomialRingULift (p n : ℕ) : Type u := MvPolynomial (ULift.{0} (Fin n)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrimeULift.{u} p n)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.natCast_p_eq_zero_doublePolynomialRing : ((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.DoublePolynomialRing.{u} p n) = 0 := by
  rw [← map_natCast (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrimeULift.{u} p n →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.DoublePolynomialRing p n), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.natCast_p_eq_zero_modP, map_zero]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.perturbedVariable (xs : Finset (Fin n)) (γ : Fin n → ℕ) (i : Fin n) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.DoublePolynomialRing.{u} p n :=
  C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.reduceModP (X i)) + C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.reduceModP (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.scaledMonomialInt xs γ i)) * X i

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.perturbHom (xs : Finset (Fin n)) (γ : Fin n → ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrimeULift.{u} p n →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.DoublePolynomialRing.{u} p n :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.liftModP _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.natCast_p_eq_zero_doublePolynomialRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.perturbedVariable xs γ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.perturbHom_reduceModP_X (xs : Finset (Fin n)) (γ : Fin n → ℕ) (i : Fin n) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.perturbHom (p := p) xs γ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.reduceModP (X i)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.perturbedVariable xs γ i := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.perturbHom, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.liftModP_reduceModP, eval₂_X]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.perturbHomULift (xs : Finset (Fin n)) (γ : Fin n → ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.DoublePolynomialRingULift.{u} p n →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.DoublePolynomialRing.{u} p n :=
  eval₂Hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.perturbHom xs γ) (fun j => X j.down)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.perturbationEquation (xs : Finset (Fin n)) (γ : Fin n → ℕ) (i : Fin n) : MvPolynomial (Fin n) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.DoublePolynomialRingULift.{u} p n) :=
  X i + MvPolynomial.map (Int.castRingHom _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.scaledMonomialInt xs γ i) * C (X (ULift.up i)) - C (C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.reduceModP (X i)))

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.Perturbations
