import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralClosureCoefficientMaps
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupChains
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ : Type}

theorem mapsIntoIntegralClosureCoeffs_mul (hIc : IntegralClosureOfIdealProperties vk) (τ : PowerSeriesHom vk K σ) {R : Subalgebra vk.integer K} (hk : MapsCoeffsInto τ R) {M N : Submodule R K}
    (hM : MapsIntoIntegralClosureCoeffs τ R M) (hN : MapsIntoIntegralClosureCoeffs τ R N) : MapsIntoIntegralClosureCoeffs τ R (M * N) := by
  classical
  intro x hx
  have hT : span R (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R ((M * N : Submodule R K) : Set K)) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R ((M * N : Submodule R K) : Set K) :=
    (hIc.span (R := R)).1
  rw [Submodule.mul_eq_span_mul_set] at hx
  rw [← hT]
  refine hasCoeffsIn_span_of_mem_span τ hk (fun y hy => ?_) x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.1 hy
  intro e
  rw [map_mul, MvPowerSeries.coeff_mul]
  refine Submodule.sum_mem _ fun q _ => ?_
  have h := hIc.mul (hM a ha q.1) (hN b hb q.2)
  rw [Submodule.span_eq, Submodule.span_eq] at h
  exact Submodule.subset_span h

theorem mapsIntoIntegralClosureCoeffs_pow_succ (hIc : IntegralClosureOfIdealProperties vk) (τ : PowerSeriesHom vk K σ) {R : Subalgebra vk.integer K} (hk : MapsCoeffsInto τ R) {M : Submodule R K}
    (hM : MapsIntoIntegralClosureCoeffs τ R M) : ∀ n : ℕ, MapsIntoIntegralClosureCoeffs τ R (M ^ (n + 1))
  | 0 => by rw [zero_add, pow_one]; exact hM
  | n + 1 => by rw [pow_succ]; exact mapsIntoIntegralClosureCoeffs_mul hIc τ hk (mapsIntoIntegralClosureCoeffs_pow_succ hIc τ hk hM n) hM

theorem idealMul_idealPow_eq_span_pow_mul {R : Subalgebra vk.integer K} (I J : IdealSheaf vk K) (n : ℕ) :
    idealMul (idealPow I n) J R =
      ((Submodule.span R (I R) ^ n * Submodule.span R (J R) : Submodule R K) : Set K) := by
  have e : (Submodule.span R (I R) ^ n : Submodule R K) =
      Submodule.span R ((Submodule.span R (I R) ^ n : Submodule R K) : Set K) := (Submodule.span_eq _).symm
  rw [e, Submodule.span_mul_span]
  unfold idealMul span idealPow
  congr 2
  ext f
  simp only [Set.mem_mul]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupChains
