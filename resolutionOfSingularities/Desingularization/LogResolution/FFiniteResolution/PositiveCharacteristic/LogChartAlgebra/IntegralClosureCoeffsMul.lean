import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.IntegralClosureCoeffs
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IntegralClosureCoefficients
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

theorem hasCoeffsInIntegralClosure_mul (hIc : IntegralClosureProperties k) (τ : PowerSeriesHom k K σ) {R : Subalgebra k K} (hk : Preserves τ R) {M N : Submodule R K}
    (hM : HasCoeffsInIntegralClosure τ R M) (hN : HasCoeffsInIntegralClosure τ R N) : HasCoeffsInIntegralClosure τ R (M * N) := by
  classical
  intro x hx
  have hT : spanIn R (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R ((M * N : Submodule R K) : Set K)) = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R ((M * N : Submodule R K) : Set K) :=
    (hIc.span (R := R)).1
  rw [Submodule.mul_eq_span_mul_set] at hx
  rw [← hT]
  refine hasCoeffsIn_spanIn_of_mem_spanIn τ hk (fun y hy => ?_) x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.1 hy
  intro e
  rw [map_mul, MvPowerSeries.coeff_mul]
  refine Submodule.sum_mem _ fun q _ => ?_
  have h := hIc.mul (hM a ha q.1) (hN b hb q.2)
  rw [Submodule.span_eq, Submodule.span_eq] at h
  exact Submodule.subset_span h

theorem hasCoeffsInIntegralClosure_pow_succ (hIc : IntegralClosureProperties k) (τ : PowerSeriesHom k K σ) {R : Subalgebra k K} (hk : Preserves τ R) {M : Submodule R K}
    (hM : HasCoeffsInIntegralClosure τ R M) : ∀ n : ℕ, HasCoeffsInIntegralClosure τ R (M ^ (n + 1))
  | 0 => by rw [zero_add, pow_one]; exact hM
  | n + 1 => by rw [pow_succ]; exact hasCoeffsInIntegralClosure_mul hIc τ hk (hasCoeffsInIntegralClosure_pow_succ hIc τ hk hM n) hM

theorem mulIdeal_powIdeal_eq_span_pow_mul {R : Subalgebra k K} (I J : IdealSheaf k K) (n : ℕ) :
    mulIdeal (powIdeal I n) J R =
      ((Submodule.span R (I R) ^ n * Submodule.span R (J R) : Submodule R K) : Set K) := by
  have e : (Submodule.span R (I R) ^ n : Submodule R K) =
      Submodule.span R ((Submodule.span R (I R) ^ n : Submodule R K) : Set K) := (Submodule.span_eq _).symm
  rw [e, Submodule.span_mul_span]
  unfold mulIdeal spanIn powIdeal
  congr 2
  ext f
  simp only [Set.mem_mul]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IntegralClosureCoefficients
