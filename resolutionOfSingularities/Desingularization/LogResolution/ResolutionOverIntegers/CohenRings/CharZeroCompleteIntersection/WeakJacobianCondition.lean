import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharZeroCompleteIntersection.PartialDerivativesOverPowerSeries
open Polynomial

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.WeakJacobianCondition

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero

section
variable {R : Type u} [CommRing R]

def WeakJacobianConditionAt {ι : Type} (d : ι → IntDerivation R) (q : Ideal R) : Prop :=
  ∀ x ∈ q, (∀ k, (d k).1 x ∈ q) → ∃ s ∉ q, s * x ∈ q ^ 2

theorem weakJacobianCondition_iff_forall_weakJacobianConditionAt {ι : Type} (d : ι → IntDerivation R) : WeakJacobianCondition d ↔ ∀ q : Ideal R, q.IsPrime → WeakJacobianConditionAt d q :=
  ⟨fun h q hq x hx hd => @h q hq x hx hd, fun h q hq x hx hd => h q hq x hx hd⟩

theorem intDerivation_mem_of_mem_sq (d : IntDerivation R) (q : Ideal R) {x : R} (hx : x ∈ q ^ 2) : d.1 x ∈ q := by
  rw [pow_two] at hx
  refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) fun a b ha hb => ?_
  · rw [d.2]; exact q.add_mem (q.mul_mem_right _ ha) (q.mul_mem_right _ hb)
  · rw [map_add]; exact q.add_mem ha hb

theorem intDerivation_polynomial_apply_eq_of_eq (D₁ D₂ : IntDerivation R[X]) (hC : ∀ a, D₁.1 (C a) = D₂.1 (C a)) (hX : D₁.1 X = D₂.1 X)
    (p : R[X]) : D₁.1 p = D₂.1 p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    induction n with
    | zero => simp [hC]
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, D₁.2, D₂.2, ih, hX]

noncomputable def polynomialExtendDerHom (d : IntDerivation R) (x : R[X]) : R[X] →+* TrivSqZeroExt R[X] R[X] :=
  eval₂RingHom (trivSqZeroExtHomOfDer C d) (TrivSqZeroExt.inl X + TrivSqZeroExt.inr x)

theorem polynomialExtendDerHom_fst (d : IntDerivation R) (x : R[X]) (G : R[X]) : (polynomialExtendDerHom d x G).fst = G := by
  induction G using Polynomial.induction_on' with
  | add f g hf hg => simp [hf, hg]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    simp [polynomialExtendDerHom, trivSqZeroExtHomOfDer]

noncomputable def polynomialExtendDer (d : IntDerivation R) (x : R[X]) : IntDerivation R[X] :=
  ⟨{ toFun := fun G => (polynomialExtendDerHom d x G).snd, map_zero' := by simp, map_add' := by simp }, fun a b => by
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_mul, TrivSqZeroExt.snd_mul, polynomialExtendDerHom_fst]
    simp [mul_comm]⟩

theorem polynomialExtendDer_C (d : IntDerivation R) (x : R[X]) (r : R) : (polynomialExtendDer d x).1 (C r) = C (d.1 r) := by
  simp [polynomialExtendDer, polynomialExtendDerHom, trivSqZeroExtHomOfDer]

theorem polynomialExtendDer_X (d : IntDerivation R) (x : R[X]) : (polynomialExtendDer d x).1 X = x := by
  simp [polynomialExtendDer, polynomialExtendDerHom]

noncomputable def polynomialCoeffDer (d : IntDerivation R) : IntDerivation R[X] := polynomialExtendDer d 0

noncomputable def polynomialDerivative : IntDerivation R[X] := polynomialExtendDer zeroDer 1

theorem polynomialCoeffDer_C (d : IntDerivation R) (r : R) : (polynomialCoeffDer d).1 (C r) = C (d.1 r) := polynomialExtendDer_C d 0 r

theorem polynomialCoeffDer_X (d : IntDerivation R) : (polynomialCoeffDer d).1 X = 0 := polynomialExtendDer_X d 0

theorem polynomialCoeffDer_monomial (d : IntDerivation R) (n : ℕ) (a : R) : (polynomialCoeffDer d).1 (monomial n a) = monomial n (d.1 a) := by
  rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial]
  induction n with
  | zero => simp [polynomialCoeffDer_C]
  | succ n ih => rw [pow_succ, ← mul_assoc, (polynomialCoeffDer d).2, ih, polynomialCoeffDer_X]; ring

theorem coeff_polynomialCoeffDer (d : IntDerivation R) (p : R[X]) (n : ℕ) : ((polynomialCoeffDer d).1 p).coeff n = d.1 (p.coeff n) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, coeff_add, hp, hq, coeff_add, map_add]
  | monomial k a =>
    rw [polynomialCoeffDer_monomial, Polynomial.coeff_monomial_apply, Polynomial.coeff_monomial_apply]
    split_ifs <;> simp

theorem polynomialDerivative_apply (p : R[X]) : polynomialDerivative.1 p = derivative p := by
  let D : IntDerivation R[X] := derOfDerivation (Polynomial.derivative' (R := R))
  have := intDerivation_polynomial_apply_eq_of_eq polynomialDerivative D (fun a => by
      rw [polynomialDerivative, polynomialExtendDer_C]
      change C ((0 : R →+ R) a) = Polynomial.derivative (C a)
      simp)
    (by rw [polynomialDerivative, polynomialExtendDer_X]; change (1 : R[X]) = Polynomial.derivative X; simp) p
  rw [this]; rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.WeakJacobianCondition
