import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.CompleteIntersectionPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharZeroCompleteIntersection.NewtonLemma
open MvPolynomial

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

namespace AdicLimitsFixingVariables

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.NewtonApproximation

variable {κ : Type u} [Field κ] {m N : ℕ} {E : Type u} [CommRing E]

theorem polynomialVariable_eq_varOverPolynomial (v : Fin m ⊕ Fin N) : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction.polynomialVariable κ m N v = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.NewtonApproximation.varOverPolynomial κ m N v := by
  cases v <;> rfl

theorem pderivOverPolynomial_varOverPolynomial_of_ne {k v : Fin m ⊕ Fin N} (h : v ≠ k) : (pderivOverPolynomial κ m N k).1 (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.NewtonApproximation.varOverPolynomial κ m N v) = 0 := by
  rcases k with i | j <;> rcases v with i' | j'
  · have hne : i' ≠ i := fun e => h (by rw [e])
    show (extendDerMvPolynomial (derOfDerivation (MvPolynomial.pderiv (R := κ) i)) 0).1 (C (X i')) = 0
    rw [extendDerMvPolynomial_C]
    show C (MvPolynomial.pderiv (R := κ) i (X i')) = 0
    rw [MvPolynomial.pderiv_X_of_ne hne, map_zero]
  · show (extendDerMvPolynomial (derOfDerivation (MvPolynomial.pderiv (R := κ) i)) 0).1 (X j') = 0
    rw [extendDerMvPolynomial_X]; rfl
  · show (extendDerMvPolynomial zeroDer (Pi.single j 1)).1 (C (X i')) = 0
    rw [extendDerMvPolynomial_C]; simp [zeroDer]
  · have hne : j' ≠ j := fun e => h (by rw [e])
    show (extendDerMvPolynomial zeroDer (Pi.single j 1)).1 (X j') = 0
    rw [extendDerMvPolynomial_X, Pi.single_eq_of_ne hne]

def EqOnConstantsAndVariablesNotInRange (φ : MvPolynomialOverPolynomial κ m N →+* E) {l : ℕ} (s : Fin l → Fin m ⊕ Fin N) (ψ : MvPolynomialOverPolynomial κ m N →+* E) : Prop :=
  (∀ c : κ, ψ (algebraMap κ _ c) = φ (algebraMap κ _ c)) ∧
    ∀ v, v ∉ Set.range s → ψ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.NewtonApproximation.varOverPolynomial κ m N v) = φ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.NewtonApproximation.varOverPolynomial κ m N v)

theorem admitsFirstOrderMoves_eqOnConstantsAndVariablesNotInRange (π : E) (φ : MvPolynomialOverPolynomial κ m N →+* E) {l : ℕ} (s : Fin l → Fin m ⊕ Fin N) :
    AdmitsFirstOrderMoves π (EqOnConstantsAndVariablesNotInRange φ s) (pderivOverPolynomial κ m N ∘ s) := by
  intro ψ hψ a _ y
  refine ⟨_, ⟨fun c => (substPolynomial_algebraMap _ _ c).trans (hψ.1 c), fun v hv => ?_⟩,
    pow_two_mul_dvd_substPolynomial_sub π ψ (pderivOverPolynomial κ m N ∘ s) (fun j c => pderivOverPolynomial_algebraMap (s j) c) a y⟩
  rw [substPolynomial_var, ← hψ.2 v hv]
  have h0 : ∀ j, y j * ψ (((pderivOverPolynomial κ m N ∘ s) j).1 (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.NewtonApproximation.varOverPolynomial κ m N v)) = 0 := fun j => by
    rw [Function.comp_apply, pderivOverPolynomial_varOverPolynomial_of_ne (fun e => hv ⟨j, e.symm⟩), map_zero, mul_zero]
  rw [Finset.sum_eq_zero fun j _ => h0 j, mul_zero, add_zero]

theorem isClosedUnderAdicLimits_eqOnConstantsAndVariablesNotInRange {π : E} (hπ : IsAdicComplete (Ideal.span {π}) E) (φ : MvPolynomialOverPolynomial κ m N →+* E) {l : ℕ} (s : Fin l → Fin m ⊕ Fin N) :
    IsClosedUnderAdicLimits π (EqOnConstantsAndVariablesNotInRange φ s) := by
  intro Ψ t ht h
  refine ⟨fun c => sub_eq_zero.1 (eq_zero_of_forall_pow_dvd hπ fun k => ?_), fun v hv => sub_eq_zero.1 (eq_zero_of_forall_pow_dvd hπ fun k => ?_)⟩
  · have := h k (algebraMap κ _ c); rwa [(ht k).1 c] at this
  · have := h k (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.NewtonApproximation.varOverPolynomial κ m N v); rwa [(ht k).2 v hv] at this

end AdicLimitsFixingVariables

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction.AdicLimitsFixingVariables in
theorem newtonLiftFixingOtherVariables : NewtonLiftFixingOtherVariables.{u} := by
  intro κ _ m N E _ π hπ φ l F s a n han hj hF
  obtain ⟨ψ, hS, h0, h1⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.NewtonApproximation.exists_common_zero_of_jacobianDet_dvd hπ F (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.pderivOverPolynomial κ m N ∘ s) (admitsFirstOrderMoves_eqOnConstantsAndVariablesNotInRange π φ s) (isClosedUnderAdicLimits_eqOnConstantsAndVariablesNotInRange hπ φ s) φ
    ⟨fun _ => rfl, fun _ _ => rfl⟩ a n han hj hF
  exact ⟨ψ, h0, hS.1, h1, fun v hv => by rw [polynomialVariable_eq_varOverPolynomial]; exact hS.2 v hv⟩

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
