import Desingularization.SemistableReduction.StableCharts.CenterAdjoinRange
import Desingularization.SemistableReduction.StableCharts.ExtendedEmbeddingRange
import Desingularization.SemistableReduction.StableCharts.GaussExtensionCriteria
import Desingularization.SemistableReduction.StableCharts.ChartDescentAndHenselRoots
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace StableToricRefinement
namespace AutomorphismPoints
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem norm_eq_of_norm_sub_lt {x y : Ω} (h : ‖y - x‖ < ‖x‖) : ‖y‖ = ‖x‖ := by
  have hy : ‖y‖ ≤ max ‖y - x‖ ‖x‖ := by
    simpa using IsUltrametricDist.norm_add_le_max (y - x) x
  have hx : ‖x‖ ≤ max ‖x - y‖ ‖y‖ := by
    simpa using IsUltrametricDist.norm_add_le_max (x - y) y
  rw [norm_sub_rev] at hx
  rcases le_max_iff.1 hx with hx | hx
  · exact absurd hx (not_le.2 h)
  · exact le_antisymm (hy.trans (max_le h.le le_rfl)) hx

theorem exists_localHenselization_extending_points (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (hPointsExtend : PointsExtendToHenselization k Ω) (Z : LaterGaussExtension Y) :
    ∃ (S₁ : Subalgebra k Ω) (hRS : productChartRing Z.R₁ a ≤ S₁), (S₁ : Set Ω) = localHenselization (normValuation Ω) (productChartRing Z.R₁ a) ∧
      (∀ f ∈ S₁, normValuation Ω f = 1 → f⁻¹ ∈ S₁) ∧
      (∀ π : productChartRing Z.R₁ a →ₐ[k] Ω, (∀ f, ‖π f‖ ≤ 1 ∧ (‖(f : Ω)‖ < 1 → ‖π f‖ < 1)) →
        ∃ π' : S₁ →ₐ[k] Ω, IsCentredPoint S₁ ![] π' ∧ π'.comp (Subalgebra.inclusion hRS) = π) ∧
      (∀ π' ρ' : S₁ →ₐ[k] Ω, IsCentredPoint S₁ ![] π' → IsCentredPoint S₁ ![] ρ' →
        (∀ f : productChartRing Z.R₁ a, ‖ρ' (Subalgebra.inclusion hRS f) - π' (Subalgebra.inclusion hRS f)‖ < 1) →
          ∀ f, ‖ρ' f - π' f‖ < 1) := by
  obtain ⟨C', hC', -⟩ := hP1 _ Z.R₁ N a (MonomialElements.isGaussTuple_fieldRange_extendedEmbedding Z)
  obtain ⟨⟨S₁, hS₁, hRS, -, hinv⟩, -⟩ := hLF _ C'
  obtain ⟨hex, hcl, -⟩ := hPointsExtend _ C' S₁ hRS hS₁
  rw [← hC']
  refine ⟨S₁, hRS, hS₁, hinv, fun π hπ => ?_, fun π' ρ' h1 h2 h3 => hcl π' h1 ρ' h2 h3⟩
  obtain ⟨π', ⟨h1, h2⟩, -⟩ := hex π ⟨hπ, fun i => Fin.elim0 i⟩
  exact ⟨π', h1, h2⟩

end
end AutomorphismPoints
end StableToricRefinement
end Desingularization.SemistableReduction.FormalFlows
