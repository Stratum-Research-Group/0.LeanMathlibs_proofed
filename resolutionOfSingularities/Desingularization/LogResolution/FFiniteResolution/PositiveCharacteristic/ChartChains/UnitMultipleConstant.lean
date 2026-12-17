import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.LogRegularLocalRingAdjoin
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.CubeCoordinateDataExists
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K K' Kc : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Field Kc] [Algebra k Kc]
  {σ : Type}

theorem hasCoeffsIn_one (S : Subalgebra k K) : HasCoeffsIn (S : Set K) (1 : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_one]
  split_ifs
  · exact S.one_mem
  · exact S.zero_mem

theorem hasCoeffsIn_mul {S : Subalgebra k K} {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (S : Set K) F)
    (hG : HasCoeffsIn (S : Set K) G) : HasCoeffsIn (S : Set K) (F * G) := by
  classical
  intro d
  rw [coeff_mul]
  exact Subalgebra.sum_mem _ fun p _ => Subalgebra.mul_mem _ (hF _) (hG _)

theorem isUnitMultiple_of_eq_C {S : Subalgebra k K} {τ : PowerSeriesHom k K σ} {m : K} (h : τ m = C m) : IsUnitMultiple (S : Set K) τ m :=
  ⟨1, hasCoeffsIn_one S, by simp, by rw [h, mul_one]⟩

theorem isUnitMultiple_bot_of_eq_C {τ : PowerSeriesHom k K σ} {m : K} (h : τ m = C m) : IsUnitMultiple ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) τ m :=
  ⟨1, hasCoeffsIn_one _, by simp, by rw [h, mul_one]⟩

theorem isUnitMultiple_bot_of_eq_C_mul_one_add_X {τ : PowerSeriesHom k K Unit} {m : K} (h : τ m = C m * (1 + X ())) :
    IsUnitMultiple ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) τ m := by
  classical
  refine ⟨1 + X (), fun d => ?_, by simp, h⟩
  rw [map_add, coeff_one, coeff_X]
  refine (⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K).add_mem ?_ ?_ <;> split_ifs <;>
    first | exact (⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K).one_mem | exact (⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K).zero_mem

theorem isUnitMultiple_of_isUnitMultiple_bot {S : Subalgebra k K} {τ : K → MvPowerSeries σ K} {m : K}
    (h : IsUnitMultiple ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) τ m) : IsUnitMultiple (S : Set K) τ m := by
  obtain ⟨u, hu, hu1, hτ⟩ := h
  exact ⟨u, fun d => GlobalPresentations.mem_of_mem_primeSubfield_bot S (hu d), hu1, hτ⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.CubeCoordinateDataExists
