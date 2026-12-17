import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharZeroCompleteIntersection.JacobianApproximation
open MvPolynomial
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.NewtonApproximation

section
variable {κ : Type u} [Field κ] {m N : ℕ}

theorem mapToPowerSeries_pderivOverPolynomial_X (k : Fin m ⊕ Fin N) (j : Fin N) :
    mapToPowerSeries κ m N ((pderivOverPolynomial κ m N k).1 (X j)) = (pderivOverPowerSeries κ m N k).1 (X j) := by
  cases k with
  | inl i => simp [pderivOverPolynomial, pderivOverPowerSeries, extendDerMvPolynomial_X]
  | inr j' =>
    simp only [pderivOverPolynomial, pderivOverPowerSeries, extendDerMvPolynomial_X, Pi.single_apply]
    split_ifs <;> simp

theorem mapToPowerSeries_comp_pderivOverPolynomial (k : Fin m ⊕ Fin N) : mapToPowerSeries κ m N ∘ (pderivOverPolynomial κ m N k).1 = (pderivOverPowerSeries κ m N k).1 ∘ mapToPowerSeries κ m N := by
  funext f
  simp only [Function.comp_apply]
  induction f using MvPolynomial.induction_on with
  | C a =>
    cases k with
    | inl i =>
      simp only [pderivOverPolynomial, pderivOverPowerSeries, extendDerMvPolynomial_C, mapToPowerSeries, map_C]
      simp [derOfDerivation, mvPowerSeriesPDeriv, MvPowerSeries.pderiv_coe]
    | inr j =>
      simp only [pderivOverPolynomial, pderivOverPowerSeries]; rw [extendDerMvPolynomial_C]; simp only [mapToPowerSeries, map_C]; rw [extendDerMvPolynomial_C]; simp [zeroDer]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f j hf =>
    rw [(pderivOverPolynomial κ m N k).2, map_add, map_mul, map_mul, hf, mapToPowerSeries_pderivOverPolynomial_X, map_mul, (pderivOverPowerSeries κ m N k).2]
    simp [mapToPowerSeries]

theorem mapToPowerSeries_algebraMap (c : κ) : mapToPowerSeries κ m N (algebraMap κ _ c) = algebraMap κ (MvPolynomialOverPowerSeries κ m N) c := by
  simp [mapToPowerSeries, MvPolynomial.algebraMap_eq]
  rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.NewtonApproximation
