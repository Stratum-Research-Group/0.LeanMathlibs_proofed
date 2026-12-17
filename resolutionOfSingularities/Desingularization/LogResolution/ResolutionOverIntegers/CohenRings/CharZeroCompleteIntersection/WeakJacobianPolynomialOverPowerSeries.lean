import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharZeroCompleteIntersection.WeakJacobianPowerSeries
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.WeakJacobianCondition

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero MvPolynomial

section
variable {A : Type u} [CommRing A]

theorem apply_ringEquiv_eq_of_eq_on_C_of_eq_on_X {σ : Type} {R' : Type u} [CommRing R'] (e : MvPolynomial σ A ≃+* R')
    (D : IntDerivation (MvPolynomial σ A)) (D' : IntDerivation R') (hC : ∀ a, D'.1 (e (C a)) = e (D.1 (C a)))
    (hX : ∀ j, D'.1 (e (X j)) = e (D.1 (X j))) (x : MvPolynomial σ A) : D'.1 (e x) = e (D.1 x) := by
  induction x using MvPolynomial.induction_on with
  | C a => exact hC a
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p j ih => rw [map_mul, D'.2, D.2, map_add, map_mul, map_mul, ih, hX]

end

section
variable (κ : Type u) [Field κ]

theorem pderivOverPowerSeries_inl_C {m N : ℕ} (i : Fin m) (a : FormalPowerSeriesRing κ m) : (pderivOverPowerSeries κ m N (Sum.inl i)).1 (C a) = C ((mvPowerSeriesPDeriv κ i).1 a) :=
  extendDerMvPolynomial_C _ _ a

theorem pderivOverPowerSeries_inl_X {m N : ℕ} (i : Fin m) (j : Fin N) : (pderivOverPowerSeries κ m N (Sum.inl i)).1 (X j) = 0 := extendDerMvPolynomial_X _ _ j

theorem pderivOverPowerSeries_inr_C {m N : ℕ} (i : Fin N) (a : FormalPowerSeriesRing κ m) : (pderivOverPowerSeries κ m N (Sum.inr i)).1 (C a) = 0 := by
  change (extendDerMvPolynomial zeroDer (Pi.single i 1)).1 (C a) = 0
  rw [extendDerMvPolynomial_C]; simp [zeroDer]

theorem pderivOverPowerSeries_inr_X {m N : ℕ} (i j : Fin N) :
    (pderivOverPowerSeries κ m N (Sum.inr i)).1 (X j) = Pi.single (M := fun _ => MvPolynomialOverPowerSeries κ m N) i 1 j := extendDerMvPolynomial_X _ _ j

theorem isUnit_natCast_mvPolynomialOverPowerSeries (m N : ℕ) [CharZero κ] : ∀ n : ℕ, n ≠ 0 → IsUnit (n : MvPolynomialOverPowerSeries κ m N) := fun n hn => by
  have h2 := (isUnit_natCast_formalPowerSeriesRing κ m n hn).map (C (σ := Fin N) (R := FormalPowerSeriesRing κ m))
  rwa [map_natCast] at h2

theorem weakJacobianCondition_pderivOverPowerSeries_zero (m : ℕ) [CharZero κ] : WeakJacobianCondition (pderivOverPowerSeries κ m 0) := by
  rw [weakJacobianCondition_iff_forall_weakJacobianConditionAt]
  intro P hP
  let e : MvPolynomialOverPowerSeries κ m 0 ≃+* FormalPowerSeriesRing κ m := (MvPolynomial.isEmptyAlgEquiv (FormalPowerSeriesRing κ m) (Fin 0)).toRingEquiv
  refine weakJacobianConditionAt_of_ringEquiv (pderivOverPowerSeries κ m 0) (fun i : Fin m => mvPowerSeriesPDeriv κ i) e Sum.inl (fun l x => ?_) P ?_
  · refine (apply_ringEquiv_eq_of_eq_on_C_of_eq_on_X e _ _ (fun a => ?_) (fun j => j.elim0) x)
    have hb : ∀ b, e (C b) = b := fun b => by
      exact (MvPolynomial.isEmptyAlgEquiv (FormalPowerSeriesRing κ m) (Fin 0)).commutes b
    rw [pderivOverPowerSeries_inl_C, hb, hb]
  · exact (weakJacobianCondition_iff_forall_weakJacobianConditionAt _).1 (weakJacobianCondition_mvPowerSeriesPDeriv κ m) _ (Ideal.comap_isPrime _ _)

def finSuccIndexMap {m N : ℕ} : Option (Fin m ⊕ Fin N) → Fin m ⊕ Fin (N + 1)
  | none => Sum.inr 0
  | some (Sum.inl i) => Sum.inl i
  | some (Sum.inr j) => Sum.inr j.succ

theorem weakJacobianCondition_pderivOverPowerSeries_succ (m N : ℕ) [CharZero κ] (h : WeakJacobianCondition (pderivOverPowerSeries κ m N)) : WeakJacobianCondition (pderivOverPowerSeries κ m (N + 1)) := by
  rw [weakJacobianCondition_iff_forall_weakJacobianConditionAt]
  intro P hP
  let e : MvPolynomialOverPowerSeries κ m (N + 1) ≃+* Polynomial (MvPolynomialOverPowerSeries κ m N) := (MvPolynomial.finSuccEquiv (FormalPowerSeriesRing κ m) N).toRingEquiv
  have he0 : e (X 0) = Polynomial.X := MvPolynomial.finSuccEquiv_X_zero
  have heS : ∀ j : Fin N, e (X j.succ) = Polynomial.C (X j) := fun j => MvPolynomial.finSuccEquiv_X_succ
  have heC : ∀ a : FormalPowerSeriesRing κ m, e (C a) = Polynomial.C (C a) := fun a => by
    simp [e, MvPolynomial.finSuccEquiv_apply]
  have hpoly : WeakJacobianCondition (polynomialDerFamily (pderivOverPowerSeries κ m N)) := weakJacobianCondition_polynomialDerFamily _ (isUnit_natCast_mvPolynomialOverPowerSeries κ m N) h
  refine weakJacobianConditionAt_of_ringEquiv (pderivOverPowerSeries κ m (N + 1)) (polynomialDerFamily (pderivOverPowerSeries κ m N)) e finSuccIndexMap (fun l x => ?_) P ?_
  · refine apply_ringEquiv_eq_of_eq_on_C_of_eq_on_X e _ _ (fun a => ?_) (fun j => ?_) x
    · rw [heC]
      rcases l with _ | i | i
      · simp only [polynomialDerFamily, Option.elim, finSuccIndexMap]
        rw [polynomialDerivative_apply, Polynomial.derivative_C, pderivOverPowerSeries_inr_C, map_zero]
      · simp only [polynomialDerFamily, Option.elim, finSuccIndexMap]
        rw [polynomialCoeffDer_C, pderivOverPowerSeries_inl_C, pderivOverPowerSeries_inl_C, heC]
      · simp only [polynomialDerFamily, Option.elim, finSuccIndexMap]
        rw [polynomialCoeffDer_C, pderivOverPowerSeries_inr_C, pderivOverPowerSeries_inr_C, map_zero, map_zero]
    · refine Fin.cases ?_ (fun j => ?_) j
      · rw [he0]
        rcases l with _ | i | i
        · simp only [polynomialDerFamily, Option.elim, finSuccIndexMap]
          rw [polynomialDerivative_apply, Polynomial.derivative_X, pderivOverPowerSeries_inr_X]; simp
        · simp only [polynomialDerFamily, Option.elim, finSuccIndexMap]
          rw [polynomialCoeffDer_X, pderivOverPowerSeries_inl_X, map_zero]
        · simp only [polynomialDerFamily, Option.elim, finSuccIndexMap]
          rw [polynomialCoeffDer_X, pderivOverPowerSeries_inr_X, Pi.single_apply, if_neg (Fin.succ_ne_zero i).symm, map_zero]
      · rw [heS]
        rcases l with _ | i | i
        · simp only [polynomialDerFamily, Option.elim, finSuccIndexMap]
          rw [polynomialDerivative_apply, Polynomial.derivative_C, pderivOverPowerSeries_inr_X, Pi.single_apply, if_neg (Fin.succ_ne_zero j),
            map_zero]
        · simp only [polynomialDerFamily, Option.elim, finSuccIndexMap]
          rw [polynomialCoeffDer_C, pderivOverPowerSeries_inl_X, pderivOverPowerSeries_inl_X, map_zero, map_zero]
        · simp only [polynomialDerFamily, Option.elim, finSuccIndexMap]
          rw [polynomialCoeffDer_C, pderivOverPowerSeries_inr_X, pderivOverPowerSeries_inr_X, Pi.single_apply, Pi.single_apply]
          by_cases hij : j = i
          · subst hij; simp
          · rw [if_neg hij, if_neg (fun h => hij (Fin.succ_injective _ h)), map_zero, map_zero]
  · exact (weakJacobianCondition_iff_forall_weakJacobianConditionAt _).1 hpoly _ (Ideal.comap_isPrime _ _)

theorem weakJacobianCondition_pderivOverPowerSeries (m N : ℕ) [CharZero κ] : WeakJacobianCondition (pderivOverPowerSeries κ m N) := by
  induction N with
  | zero => exact weakJacobianCondition_pderivOverPowerSeries_zero κ m
  | succ N ih => exact weakJacobianCondition_pderivOverPowerSeries_succ κ m N ih

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.WeakJacobianCondition

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero

theorem weakJacobianOverPowerSeriesPolyCharZero : WeakJacobianOverPowerSeriesPolyCharZero.{u} := fun κ _ _ m N => WeakJacobianCondition.weakJacobianCondition_pderivOverPowerSeries κ m N

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero
