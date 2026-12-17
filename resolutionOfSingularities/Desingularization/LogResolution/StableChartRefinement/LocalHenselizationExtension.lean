import Desingularization.LogResolution.StableChartRefinement.CenterSubalgebraAdjoin
import Desingularization.LogResolution.StableChartRefinement.PresentedFunction
import Desingularization.LogResolution.StableChartRefinement.ExtendedPointFieldRange
import Desingularization.LogResolution.StableChartRefinement.StabilityProperties
import Desingularization.LogResolution.StableChartRefinement.ChartHenselizationDescent
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StableToricRefinement
namespace AutomorphismAction
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}
variable [Desingularization.LogResolution.IsPerfectPrimeField k]

theorem norm_eq_of_norm_sub_lt {x y : Ω} (h : ‖y - x‖ < ‖x‖) : ‖y‖ = ‖x‖ := by
  have h1 : ‖y‖ ≤ max ‖y - x‖ ‖x‖ := by simpa using IsUltrametricDist.norm_add_le_max (y - x) x
  have h2 : ‖x‖ ≤ max ‖x - y‖ ‖y‖ := by simpa using IsUltrametricDist.norm_add_le_max (x - y) y
  rw [norm_sub_rev] at h2
  rcases le_max_iff.1 h2 with h2 | h2
  · exact absurd h2 (not_le.2 h)
  · exact le_antisymm (h1.trans (max_le h.le le_rfl)) h2

theorem exists_localHenselization_extending_points (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (hPointsExtend : PointsExtendToHenselization k Ω) (Z : GaussExtension Y) :
    ∃ (S₁ : Subalgebra k Ω) (hRS : centerSubalgebraSupAdjoin Z.R₁ a ≤ S₁), (S₁ : Set Ω) = localHenselization Y.pushedGround (normValuation Ω) (centerSubalgebraSupAdjoin Z.R₁ a) ∧
      (∀ f ∈ S₁, normValuation Ω f = 1 → f⁻¹ ∈ S₁) ∧
      (∀ π : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω, (∀ f, ‖π f‖ ≤ 1 ∧ (‖(f : Ω)‖ < 1 → ‖π f‖ < 1)) →
        ∃ π' : S₁ →ₐ[k] Ω, IsCentredPoint S₁ ![] π' ∧ π'.comp (Subalgebra.inclusion hRS) = π) ∧
      (∀ π' ρ' : S₁ →ₐ[k] Ω, IsCentredPoint S₁ ![] π' → IsCentredPoint S₁ ![] ρ' →
        ∀ θ : ℝ, (∀ f : centerSubalgebraSupAdjoin Z.R₁ a, ‖ρ' (Subalgebra.inclusion hRS f) - π' (Subalgebra.inclusion hRS f)‖ ≤ θ) →
          ∀ f, ‖ρ' f - π' f‖ ≤ θ) := by
  obtain ⟨C', hC', -, hG, -⟩ := hP1 _ Z.R₁ N a (MonomialElements.isGaussTuple_extendedPoint_fieldRange Z)
  have hG' := hG _ Z.chart_isCenterOfFiniteType
  obtain ⟨⟨S₁, hS₁, hRS, -, hinv⟩, -⟩ := hLF _ _ C' hG'
  obtain ⟨hex, hcl, -⟩ := hPointsExtend _ _ C' hG' (isFull_adjoinTuple Z.isValuedFunctionFieldOverGround_extendedPoint.1.1 Z.isFull_extendedPoint_fieldRange (MonomialElements.isGaussTuple_extendedPoint_fieldRange Z)) S₁ hRS hS₁
  rw [← hC']
  refine ⟨S₁, hRS, hS₁, hinv, fun π hπ => ?_, fun π' ρ' h1 h2 => (hcl π' h1 ρ' h2).2⟩
  obtain ⟨π', ⟨h1, h2⟩, -⟩ := hex π ⟨hπ, fun i => Fin.elim0 i⟩
  exact ⟨π', h1, h2⟩

end
end AutomorphismAction
end StableToricRefinement
end Desingularization.LogResolution.PushedBall
