import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.BaseMapExtension
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExistsChartTowerWithCloseCommutators
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunction

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [Algebra k F]
variable (𝒜 : ValuationAtlas k K v)

theorem norm_mul_le_one_of_nnnorm_le {j : 𝒜.ι} {μ : K} (hμ : μ ∈ 𝒜.R j) {π : 𝒜.R j →+* F} (hμn : ‖π ⟨μ, hμ⟩‖₊ = v μ)
    {ρ : ℝ≥0} (hρ : ρ * v μ ≤ 1) {m : ℕ} {s : Fin m → F} (hs : ∀ l, ‖s l‖₊ ≤ ρ) :
    ∀ l, ‖π ⟨μ, hμ⟩ * s l‖ ≤ 1 := fun l => by
  rw [norm_mul]
  have h1 : ‖π ⟨μ, hμ⟩‖ = v μ := by rw [← coe_nnnorm, hμn]
  have h2 : ‖s l‖ ≤ ρ := by exact_mod_cast hs l
  calc ‖π ⟨μ, hμ⟩‖ * ‖s l‖ ≤ v μ * ρ := by
        rw [h1]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ 1 := by rw [mul_comm]; exact_mod_cast hρ

end
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExistsChartTowerWithCloseCommutators
