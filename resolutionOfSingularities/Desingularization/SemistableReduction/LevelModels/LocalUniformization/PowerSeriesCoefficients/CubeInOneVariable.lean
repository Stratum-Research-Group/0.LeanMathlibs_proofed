import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.SpanProductSet
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.WallQuotients
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
open scoped Pointwise
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]
lemma mul_mem_span_span_pow_mul {R R₀ : Subalgebra vk.integer K} (hle : R ≤ R₀) {P B : Set K} {n : ℕ} {p q : K}
    (hp : p ∈ (Submodule.span R₀ (span R₀ P) ^ n : Submodule R₀ K)) (hq : q ∈ span R₀ B) :
    p * q ∈ span R₀ (span R {x | ∃ a ∈ ((Submodule.span R P ^ n : Submodule R K) : Set K),
      ∃ b ∈ B, x = a * b}) := by
  unfold span at hp
  rw [Submodule.span_eq, Submodule.span_pow] at hp
  have h1 : p * q ∈ Submodule.span R₀ (P ^ n) * Submodule.span R₀ B :=
    Submodule.mul_mem_mul hp hq
  rw [Submodule.span_mul_span] at h1
  refine span_subset_of_subset_span (T := P ^ n * B) ?_ h1
  rintro x ⟨y, hy, z, hz, rfl⟩
  refine subset_span (subset_span ⟨y, ?_, z, hz, rfl⟩)
  rw [SetLike.mem_coe, Submodule.span_pow]
  exact Submodule.subset_span hy
end

variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

lemma exists_mem_variety_dominated_of_isCubeInOneVariable {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {μ : B.K} {N : ℕ} (hc : IsCubeInOneVariable A B i μ N)
    {Ξ : IdealSheaf vk B.K} {R' : Subalgebra vk.integer B.K} (hR' : R' ∈ normalizedBlowup B.variety Ξ) :
    ∃ R ∈ A.variety, Dominates R' (R.map (i.restrictScalars vk.integer)) ∧ μ ∈ R' ∧ (∀ p ∈ idealPow A.F.π N R, i p / μ ∈ R') ∧
      ∃ C, R' ∈ spec C := by
  obtain ⟨R1, hR1, j, _, _, C, _, hR'C, hd⟩ := hR'
  have h1 : R1 ∈ B.F.X := hR1
  rw [hc.X_eq] at h1
  obtain ⟨R, hR, hd1, hs⟩ := h1
  refine ⟨R, hR, dominates_trans hd hd1, hd.1 (mem_of_mem_spec_normalization_adjoin hs (Or.inl (Or.inr ⟨(), rfl⟩))),
    fun p hp => hd.1 (mem_of_mem_spec_normalization_adjoin hs (Or.inr (Set.mem_iUnion.mpr ⟨(), p, hp, rfl⟩))), C, hR'C⟩

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.WallQuotients
