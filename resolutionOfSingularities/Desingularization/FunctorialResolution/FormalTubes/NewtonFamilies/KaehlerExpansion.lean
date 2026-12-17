import Desingularization.FunctorialResolution.FormalTubes.NewtonFamilies.Conditions
open Polynomial

universe u

namespace Desingularization.FunctorialResolution.FormalTubes.NewtonFamilies

open Desingularization.FunctorialResolution.FormalTubes

theorem formallySmooth_mvPolynomial_over_polynomial (k : Type u) [Field k] (R : ℕ) :
    letI := polynomialAlgebraOf (k := k) (MvPolynomial.X 0 : MvPolynomial (Fin (R + 1)) k)
    Algebra.FormallySmooth k[X] (MvPolynomial (Fin (R + 1)) k) := by
  letI := polynomialAlgebraOf (k := k) (MvPolynomial.X 0 : MvPolynomial (Fin (R + 1)) k)
  refine Algebra.FormallySmooth.of_comp_surjective fun C _ _ I _ f => ?_
  classical
  let v : Fin (R + 1) → C := Fin.cons (algebraMap k[X] C Polynomial.X)
    (fun i => (Ideal.Quotient.mk_surjective (f (MvPolynomial.X i.succ))).choose)
  let g0 : MvPolynomial (Fin (R + 1)) k →+* C :=
    MvPolynomial.eval₂Hom ((algebraMap k[X] C).comp Polynomial.C) v
  have hg0 : g0.comp (algebraMap k[X] (MvPolynomial (Fin (R + 1)) k)) = algebraMap k[X] C := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [g0, RingHom.algebraMap_toAlgebra]
    · simp [g0, v, RingHom.algebraMap_toAlgebra]
  let g : MvPolynomial (Fin (R + 1)) k →ₐ[k[X]] C :=
    { g0 with commutes' := fun p => by simpa using congrArg (fun φ => φ p) hg0 }
  refine ⟨g, ?_⟩
  apply AlgHom.coe_ringHom_injective
  apply MvPolynomial.ringHom_ext
  · intro r
    have h1 : (MvPolynomial.C r : MvPolynomial (Fin (R + 1)) k) =
        algebraMap k[X] (MvPolynomial (Fin (R + 1)) k) (Polynomial.C r) := by
      simp [RingHom.algebraMap_toAlgebra]
    simp only [AlgHom.coe_toRingHom, AlgHom.coe_comp, Function.comp_apply, h1, AlgHom.commutes]
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · have h1 : (MvPolynomial.X 0 : MvPolynomial (Fin (R + 1)) k) =
          algebraMap k[X] (MvPolynomial (Fin (R + 1)) k) Polynomial.X := by
        simp [RingHom.algebraMap_toAlgebra]
      simp only [AlgHom.coe_toRingHom, AlgHom.coe_comp, Function.comp_apply, h1, AlgHom.commutes]
    · simp only [AlgHom.coe_toRingHom, AlgHom.coe_comp, Function.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
      change Ideal.Quotient.mk I (g0 (MvPolynomial.X i.succ)) = _
      simp only [g0, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, v, Fin.cons_succ]
      exact (Ideal.Quotient.mk_surjective (f (MvPolynomial.X i.succ))).choose_spec

section

variable {k B A : Type u} [Field k] [CommRing B] [Algebra k B] [CommRing A] [Algebra k A] {F : GenericallySmoothFamily k B}

theorem polynomial_algebra_tower_eq (E : EtaleCoordinateChart F A) :
    letI := polynomialAlgebraOf (k := k) E.parameter
    letI := polynomialAlgebraOf (k := k) (MvPolynomial.X 0 : MvPolynomial (Fin (E.numCoords + 1)) k)
    letI : Algebra (MvPolynomial (Fin (E.numCoords + 1)) k) A :=
      (MvPolynomial.aeval (Fin.cons E.parameter E.coord : Fin (E.numCoords + 1) → A)).toRingHom.toAlgebra
    (algebraMap (MvPolynomial (Fin (E.numCoords + 1)) k) A).comp (algebraMap k[X] (MvPolynomial (Fin (E.numCoords + 1)) k)) =
      algebraMap k[X] A := by
  apply Polynomial.ringHom_ext
  · intro a; simp [RingHom.algebraMap_toAlgebra]
  · simp [RingHom.algebraMap_toAlgebra]

end

theorem formallySmooth_ambient : FormallySmoothOverLine.{u} := by
  intro k B A _ _ _ _ _ F E
  letI : Algebra k[X] A := polynomialAlgebraOf (k := k) E.parameter
  letI : Algebra k[X] (MvPolynomial (Fin (E.numCoords + 1)) k) :=
    polynomialAlgebraOf (k := k) (MvPolynomial.X 0 : MvPolynomial (Fin (E.numCoords + 1)) k)
  letI : Algebra (MvPolynomial (Fin (E.numCoords + 1)) k) A :=
    (MvPolynomial.aeval (Fin.cons E.parameter E.coord : Fin (E.numCoords + 1) → A)).toRingHom.toAlgebra
  haveI : Algebra.Etale (MvPolynomial (Fin (E.numCoords + 1)) k) A := E.etale_coordinates
  haveI : IsScalarTower k[X] (MvPolynomial (Fin (E.numCoords + 1)) k) A :=
    IsScalarTower.of_algebraMap_eq' (polynomial_algebra_tower_eq E).symm
  haveI := formallySmooth_mvPolynomial_over_polynomial k E.numCoords
  exact Algebra.FormallySmooth.comp k[X] (MvPolynomial (Fin (E.numCoords + 1)) k) A

theorem kaehler_expansion_in_coordinates : DifferentialExpansionInCoordinates.{u} := by
  intro k B A _ _ _ _ _ F E
  letI : Algebra k[X] A := polynomialAlgebraOf (k := k) E.parameter
  letI : Algebra (MvPolynomial (Fin (E.numCoords + 1)) k) A :=
    (MvPolynomial.aeval (Fin.cons E.parameter E.coord : Fin (E.numCoords + 1) → A)).toRingHom.toAlgebra
  haveI : Algebra.Etale (MvPolynomial (Fin (E.numCoords + 1)) k) A := E.etale_coordinates
  intro a
  let Dk := KaehlerDifferential.D k[X] A
  let δ : A → KaehlerDifferential k[X] A := fun a => Dk a - ∑ j, E.derivation j a • Dk (E.coord j)
  have hadd : ∀ a b, δ (a + b) = δ a + δ b := by
    intro a b
    simp only [δ, map_add, add_smul, Finset.sum_add_distrib]
    abel
  have hmul : ∀ a b, δ (a * b) = a • δ b + b • δ a := by
    intro a b
    simp only [δ, Derivation.leibniz, add_smul, smul_assoc, Finset.sum_add_distrib, smul_sub, Finset.smul_sum]
    abel
  have hT : Dk E.parameter = 0 := by
    have : E.parameter = algebraMap k[X] A Polynomial.X := by simp [RingHom.algebraMap_toAlgebra]
    rw [this]; exact Derivation.map_algebraMap _ _
  have hk : ∀ r : k, δ (algebraMap k A r) = 0 := by
    intro r
    have h1 : algebraMap k A r = algebraMap k[X] A (Polynomial.C r) := by
      simp [RingHom.algebraMap_toAlgebra]
    have h2 : Dk (algebraMap k A r) = 0 := by rw [h1]; exact Derivation.map_algebraMap _ _
    have h3 : ∀ j, E.derivation j (algebraMap k A r) = 0 := fun j => (E.derivation j).map_algebraMap r
    simp only [δ, h2, h3, zero_smul, Finset.sum_const_zero, sub_zero]
  have hgen : ∀ i, δ (MvPolynomial.aeval (Fin.cons E.parameter E.coord : Fin (E.numCoords + 1) → A)
      (MvPolynomial.X i : MvPolynomial (Fin (E.numCoords + 1)) k)) = 0 := by
    intro i
    rw [MvPolynomial.aeval_X]
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.cons_zero, δ, hT, E.derivation_parameter, zero_smul, Finset.sum_const_zero, sub_zero]
    · simp only [Fin.cons_succ, δ, E.derivation_coord, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
        if_true, sub_self]
  have hP : ∀ p : MvPolynomial (Fin (E.numCoords + 1)) k,
      δ (MvPolynomial.aeval (Fin.cons E.parameter E.coord : Fin (E.numCoords + 1) → A) p) = 0 := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C r => rw [MvPolynomial.aeval_C]; exact hk r
    | add p q hp hq => rw [map_add, hadd, hp, hq, add_zero]
    | mul_X p i hp => rw [map_mul, hmul, hp, hgen, smul_zero, smul_zero, add_zero]
  let δ' : Derivation (MvPolynomial (Fin (E.numCoords + 1)) k) A (KaehlerDifferential k[X] A) :=
    { toFun := δ
      map_add' := hadd
      map_smul' := fun p b => by
        change δ (algebraMap _ A p * b) = p • δ b
        rw [hmul]
        change _ + b • δ (MvPolynomial.aeval (Fin.cons E.parameter E.coord : Fin (E.numCoords + 1) → A) p) = _
        rw [hP, smul_zero, add_zero, algebraMap_smul]
      map_one_eq_zero' := by simpa using hk 1
      leibniz' := fun a b => hmul a b }
  have h0 : δ' a = 0 := by
    rw [← Derivation.liftKaehlerDifferential_comp_D δ' a,
      Subsingleton.elim (KaehlerDifferential.D (MvPolynomial (Fin (E.numCoords + 1)) k) A a) 0, map_zero]
  exact sub_eq_zero.1 h0

end Desingularization.FunctorialResolution.FormalTubes.NewtonFamilies
