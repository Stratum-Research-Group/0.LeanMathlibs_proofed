import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.DeterminantUnitLocalization

open MvPowerSeries Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedReparametrization
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def paramCoord {r : ℕ} (C : MixedCoordinates K r) {N : ℕ} (e : Fin C.m ⊕ Fin C.e ≃ Fin N) (i : Fin N) : K :=
  Sum.elim C.θ C.ω (e.symm i)

def paramRadius {r : ℕ} (C : MixedCoordinates K r) (T : K) {N : ℕ} (e : Fin C.m ⊕ Fin C.e ≃ Fin N) (i : Fin N) : K :=
  Sum.elim (fun _ => T) (fun _ => (1 : K)) (e.symm i)

theorem expansion_paramCoord {r : ℕ} {C : MixedCoordinates K r} {T : K} {p : LocalPresentation k K} (e : Fin C.m ⊕ Fin C.e ≃ Fin p.N)
    (hθ : ∀ a, p.τ (C.θ a) = MvPowerSeries.C (C.θ a) + MvPowerSeries.C T * MvPowerSeries.X (e (Sum.inl a)))
    (hω : ∀ b, p.τ (C.ω b) = MvPowerSeries.C (C.ω b) + MvPowerSeries.X (e (Sum.inr b))) (i : Fin p.N) :
    p.τ (paramCoord C e i) = MvPowerSeries.C (paramCoord C e i) + MvPowerSeries.C (paramRadius C T e i) * MvPowerSeries.X i := by
  obtain ⟨s, rfl⟩ := e.surjective i
  cases s <;> simp [paramCoord, paramRadius, hθ, hω]

theorem paramRadius_ne_zero {r : ℕ} (C : MixedCoordinates K r) {T : K} (hT : T ≠ 0) {N : ℕ} (e : Fin C.m ⊕ Fin C.e ≃ Fin N)
    (i : Fin N) : paramRadius C T e i ≠ 0 := by
  unfold paramRadius
  cases e.symm i <;> simp [hT]

theorem prod_paramRadius {r : ℕ} (C : MixedCoordinates K r) (T : K) {N : ℕ} (e : Fin C.m ⊕ Fin C.e ≃ Fin N) :
    ∏ i, paramRadius C T e i = T ^ C.m := by
  unfold paramRadius
  rw [Fintype.prod_equiv e.symm _ (Sum.elim (fun _ => T) (fun _ => (1 : K))) (fun _ => rfl)]
  simp [Fintype.prod_sum_type]

theorem allCoords_mem_of_mixedCoordsIsPBasisOfChart {r : ℕ} {C : MixedCoordinates K r} {A : Subalgebra k K} (hE : MixedCoordsIsPBasisOfChart A C) (a) : C.allCoords a ∈ A := by
  obtain ⟨h, -⟩ := hE
  have e1 : Sum.map id finSumFinEquiv.symm
      (finSumFinEquiv.symm (finSumFinEquiv (Sum.map id finSumFinEquiv a))) = a := by
    rcases a with a | a <;> simp
  have := h (finSumFinEquiv (Sum.map id finSumFinEquiv a))
  rwa [MixedCoordinates.finCoords, e1] at this

theorem paramCoord_mem_of_mixedCoordsIsPBasisOfChart {r : ℕ} {C : MixedCoordinates K r} {A : Subalgebra k K} (hE : MixedCoordsIsPBasisOfChart A C) {N : ℕ}
    (e : Fin C.m ⊕ Fin C.e ≃ Fin N) (i : Fin N) : paramCoord C e i ∈ A :=
  allCoords_mem_of_mixedCoordsIsPBasisOfChart hE (Sum.inr (e.symm i))

theorem linearCoeffDerivation_paramCoord {r : ℕ} {C : MixedCoordinates K r} {T : K} {p : LocalPresentation k K} (e : Fin C.m ⊕ Fin C.e ≃ Fin p.N)
    (hy : ∀ i, p.τ (paramCoord C e i) =
      MvPowerSeries.C (paramCoord C e i) + MvPowerSeries.C (paramRadius C T e i) * MvPowerSeries.X i) (j i : Fin p.N) :
    linearCoeffDerivation p.τ p.id0 j (paramCoord C e i) = if j = i then paramRadius C T e i else 0 := by
  classical
  rw [linearCoeffDerivation_apply, hy, map_add, coeff_C, if_neg (by simp), zero_add, coeff_C_mul, coeff_X]
  by_cases hji : j = i
  · subst hji
    simp
  · rw [if_neg (fun h => hji (Finsupp.single_left_injective one_ne_zero h)), if_neg hji, mul_zero]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedReparametrization
