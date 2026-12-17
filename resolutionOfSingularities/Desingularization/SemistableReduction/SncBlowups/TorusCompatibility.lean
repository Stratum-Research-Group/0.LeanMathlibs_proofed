import Desingularization.SemistableReduction.SncBlowups.UnitSeries
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations Desingularization.SemistableReduction.SingularLocusIdeals.TorusCarriedAndCubeTorusProduct
universe u

theorem torusCompatible_of_isTorusPresentation {k : Type u} [Field k] (hT : HasTorusPresentations k) : ∀ {K : Type u} [Field K] [Algebra k K] {j : ℕ}
    (G : Desingularization.LogRegularModels.TorusGrading k K j) (tor : LocalPresentation k K) (S R : Subalgebra k K),
    IsTorusPresentation G tor → G.IsInvariant S → S ≤ R → IsLocalSubalgebra R → InHenselization R S tor.τ := by
  intro K _ _ j G tor S R h hS hSR _
  have hloc : IsLocalizationOf S S := ⟨le_rfl, fun x hx => ⟨x, hx, 1, S.one_mem, isUnitIn_one S, (div_one x).symm⟩⟩
  have hU1 : HasUnitCoeff R (1 : MvPowerSeries (Fin tor.N) K) := ⟨0, by simpa using isUnitIn_one R⟩
  refine ⟨hSR, hT.keeps h hS hloc, 0, 0, 1, Polynomial.X, fun d => by simp, Polynomial.monic_X, fun i => ?_,
    by simp, by simpa using hU1, Subalgebra.zero_mem _, Subalgebra.one_mem _, hU1, fun d => ?_, fun f hf => ?_⟩
  · rw [Polynomial.coeff_X]
    split_ifs
    · exact Subalgebra.one_mem _
    · exact Subalgebra.zero_mem _
  · simp only [mul_zero, sub_zero, map_zero]
    exact ⟨R.zero_mem, fun hu => hu.2.1 rfl⟩
  · obtain ⟨M, hM⟩ := exists_unitSeries_mul_mem_polySubalgebra h hS hf
    refine ⟨prodOneAddXPow tor.N M * tor.τ f, le_sup_left (a := polynomialSubalgebra S (Fin tor.N)) (by simpa using hM 0),
      prodOneAddXPow tor.N M, le_sup_left (a := polynomialSubalgebra S (Fin tor.N)) (unitSeries_mem_polySubalgebra S tor.N M), ⟨0, ?_⟩, rfl⟩
    rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_unitSeries]
    exact isUnitIn_one R

end Desingularization.SemistableReduction.SingularLocusIdeals
