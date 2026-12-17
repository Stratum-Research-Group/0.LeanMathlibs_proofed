import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.LocalizedAdjoinRange
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AdjoinParamsFieldRange
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StabilityProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ChartHenselization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallNormStability
namespace PointsUnderAutomorphisms
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem norm_eq_of_norm_sub_lt {x y : Ω} (h : ‖y - x‖ < ‖x‖) : ‖y‖ = ‖x‖ := by
  have h1 : ‖y‖ ≤ max ‖y - x‖ ‖x‖ := by simpa using IsUltrametricDist.norm_add_le_max (y - x) x
  have h2 : ‖x‖ ≤ max ‖x - y‖ ‖y‖ := by simpa using IsUltrametricDist.norm_add_le_max (x - y) y
  rw [norm_sub_rev] at h2
  rcases le_max_iff.1 h2 with h2 | h2
  · exact absurd h2 (not_le.2 h)
  · exact le_antisymm (h1.trans (max_le h.le le_rfl)) h2

theorem exists_localHenselization_extending_points (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationIsLocalIdempotent k Ω (normValuation Ω)) (hChartPointsExtend : ChartPointsExtendToHenselization k Ω) (Z : LaterGaussExtension Y) :
    ∃ (S₁ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hRS : productChartRing Z.R₁ a ≤ S₁), (S₁ : Set Ω) = localHenselization (normValuation Ω) (productChartRing Z.R₁ a) ∧
      (∀ f ∈ S₁, normValuation Ω f = 1 → f⁻¹ ∈ S₁) ∧
      (∀ π : productChartRing Z.R₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω, (∀ f, ‖π f‖ ≤ 1 ∧ (‖(f : Ω)‖ < 1 → ‖π f‖ < 1)) →
        ∃ π' : S₁ →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω, IsCentredPoint S₁ ![] π' ∧ π'.comp (Subalgebra.inclusion hRS) = π) ∧
      (∀ π' ρ' : S₁ →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω, IsCentredPoint S₁ ![] π' → IsCentredPoint S₁ ![] ρ' →
        (∀ f : productChartRing Z.R₁ a, ‖ρ' (Subalgebra.inclusion hRS f) - π' (Subalgebra.inclusion hRS f)‖ < 1) →
          ∀ f, ‖ρ' f - π' f‖ < 1) := by
  obtain ⟨C', hC', -⟩ := hP1 _ Z.R₁ N a (MonomialElements.isGaussTuple_extensionEmbedding_fieldRange Z)
  obtain ⟨⟨S₁, hS₁, hRS, -, hinv⟩, -⟩ := hLF _ C'
  obtain ⟨hex, hcl, -⟩ := hChartPointsExtend _ C' S₁ hRS hS₁
  rw [← hC']
  refine ⟨S₁, hRS, hS₁, hinv, fun π hπ => ?_, fun π' ρ' h1 h2 h3 => hcl π' h1 ρ' h2 h3⟩
  obtain ⟨π', ⟨h1, h2⟩, -⟩ := hex π ⟨hπ, fun i => Fin.elim0 i⟩
  exact ⟨π', h1, h2⟩

end
end PointsUnderAutomorphisms
end BallNormStability
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
