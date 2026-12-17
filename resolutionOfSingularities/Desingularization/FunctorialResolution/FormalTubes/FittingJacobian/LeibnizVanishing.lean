import Desingularization.FunctorialResolution.FormalTubes.FittingBaseChange
universe u

open Polynomial

namespace Desingularization.FunctorialResolution.FormalTubes.FittingJacobian

variable {k : Type u} [Field k] {B : Type u} [CommRing B] [Algebra k B] {F : GenericallySmoothFamily k B}
  {A : Type u} [CommRing A] [Algebra k A] (E : EtaleCoordinateChart F A)

theorem exists_sub_mem_span_pow (N : ℕ) (b : B) : ∃ a : A, b - E.restriction a ∈ Ideal.span {F.parameter ^ N} := by
  induction N generalizing b with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih b
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp ha
    obtain ⟨a', ha'⟩ := E.surjective_mod_parameter c
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp ha'
    refine ⟨a + E.parameter ^ n * a', Ideal.mem_span_singleton'.mpr ⟨d, ?_⟩⟩
    rw [map_add, map_mul, map_pow, E.restriction_parameter]
    linear_combination (F.parameter ^ n) * hd + hc

private theorem leibnizVanishing_on_aeval {S : Type u} [CommRing S] (f : A →+* S) {P : Type u}
    [AddCommGroup P] [Module S P] (D : A →+ P) (hD : ∀ a b, D (a * b) = f a • D b + f b • D a)
    (hk : ∀ c : k, D (algebraMap k A c) = 0) (hT : D E.parameter = 0) (hy : ∀ i, D (E.coord i) = 0)
    (p : MvPolynomial (Fin (E.numCoords + 1)) k) :
    D (MvPolynomial.aeval (Fin.cons E.parameter E.coord : Fin (E.numCoords + 1) → A) p) = 0 := by
  have hgen : ∀ j, D ((Fin.cons E.parameter E.coord : Fin (E.numCoords + 1) → A) j) = 0 := by
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa only [Fin.cons_zero] using hT
    · simpa only [Fin.cons_succ] using hy j
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.aeval_C] using hk c
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p i hp => rw [map_mul, hD, hp, MvPolynomial.aeval_X, hgen i, smul_zero, smul_zero, add_zero]

private theorem leibnizVanishing_eq_zero {S : Type u} [CommRing S] (f : A →+* S) {P : Type u}
    [AddCommGroup P] [Module S P] (D : A →+ P) (hD : ∀ a b, D (a * b) = f a • D b + f b • D a)
    (hk : ∀ c : k, D (algebraMap k A c) = 0) (hT : D E.parameter = 0) (hy : ∀ i, D (E.coord i) = 0)
    (a : A) : D a = 0 := by
  letI : Module A P := Module.compHom P f
  letI : Algebra (MvPolynomial (Fin (E.numCoords + 1)) k) A :=
    (MvPolynomial.aeval (Fin.cons E.parameter E.coord : Fin (E.numCoords + 1) → A)).toRingHom.toAlgebra
  haveI : Algebra.Etale (MvPolynomial (Fin (E.numCoords + 1)) k) A := E.etale_coordinates
  letI : Module (MvPolynomial (Fin (E.numCoords + 1)) k) P :=
    Module.compHom P (f.comp (algebraMap (MvPolynomial (Fin (E.numCoords + 1)) k) A))
  haveI : IsScalarTower (MvPolynomial (Fin (E.numCoords + 1)) k) A P := ⟨fun r x p => by
    show f (algebraMap _ A r * x) • p = f (algebraMap _ A r) • f x • p
    rw [map_mul, mul_smul]⟩
  have hR : ∀ r : MvPolynomial (Fin (E.numCoords + 1)) k, D (algebraMap _ A r) = 0 :=
    fun r => leibnizVanishing_on_aeval E f D hD hk hT hy r
  let D' : Derivation (MvPolynomial (Fin (E.numCoords + 1)) k) A P :=
    Derivation.mk'
      { toFun := D
        map_add' := D.map_add
        map_smul' := fun r x => by
          show D (algebraMap _ A r * x) = f (algebraMap _ A r) • D x
          rw [hD, hR r, smul_zero, add_zero] }
      (fun x y => hD x y)
  have hsub : Subsingleton (KaehlerDifferential (MvPolynomial (Fin (E.numCoords + 1)) k) A) :=
    Algebra.FormallyUnramified.subsingleton_kaehlerDifferential
  have h := D'.liftKaehlerDifferential_comp_D a
  rw [Subsingleton.elim (KaehlerDifferential.D _ A a) 0, map_zero] at h
  exact h.symm

theorem derivation_eq_zero_of_vanishing_on_coordinates {P : Type u} [AddCommGroup P] [Module A P] [Module k P] [IsScalarTower k A P]
    (D : Derivation k A P) (hT : D E.parameter = 0) (hy : ∀ i, D (E.coord i) = 0) (a : A) : D a = 0 := by
  exact leibnizVanishing_eq_zero E (RingHom.id A) D.toLinearMap.toAddMonoidHom
    (fun x y => D.leibniz x y) (fun c => D.map_algebraMap c) hT hy a

theorem eq_zero_of_leibniz_vanishing_on_coordinates {S : Type u} [CommRing S] (f : A →+* S) {P : Type u} [AddCommGroup P] [Module S P]
    (D : A →+ P) (hD : ∀ a b, D (a * b) = f a • D b + f b • D a)
    (hk : ∀ c : k, D (algebraMap k A c) = 0) (hT : D E.parameter = 0) (hy : ∀ i, D (E.coord i) = 0) (a : A) :
    D a = 0 := by
  exact leibnizVanishing_eq_zero E f D hD hk hT hy a

end Desingularization.FunctorialResolution.FormalTubes.FittingJacobian
