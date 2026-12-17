import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.AbhyankarInequality.RootDistanceEstimates
open IntermediateField Polynomial
open scoped NNReal

universe u

namespace Desingularization.LogResolution.Henselization.RootDiscs
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

lemma aeval_eq_zero_of_aeval_minpoly_eq_zero (F : IntermediateField k Ω) (τ τ' : Ω) (hτ : IsIntegral F τ)
    (hτ' : aeval τ' (minpoly F τ) = 0) (g : F[X]) (hg : aeval τ g = 0) : aeval τ' g = 0 := by
  obtain ⟨r, rfl⟩ := minpoly.dvd F τ hg
  rw [map_mul, hτ', zero_mul]

end Desingularization.LogResolution.Henselization.RootDiscs

namespace Desingularization.LogResolution.Henselization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.Henselization.RootDiscs

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {w : Valuation Ω ℝ≥0} {p : ℕ} [Fact p.Prime] [CharP k p]

theorem powerApproximationOfStableDiscs_of_isTrivialOn (hw : IsTrivialOn k Ω w) : LocalMonomialization.PowerApproximationOfStableDiscs k Ω w p := by
  intro E T τ _ hτ h
  exact exists_pow_sub_lt_valDist_pow_of_forall_root_lt w p hw E T τ hτ h

end Desingularization.LogResolution.Henselization
