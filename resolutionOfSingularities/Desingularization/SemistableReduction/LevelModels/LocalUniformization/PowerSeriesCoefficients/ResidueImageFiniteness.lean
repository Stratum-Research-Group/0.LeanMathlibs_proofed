import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.ResidueImageDecomposition
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsResidueFrame
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem residueImage_fg {ξ O : Subalgebra vk.integer K} (ρ : ξ →ₐ[vk.integer] K') (hOξ : O ≤ ξ) (hO : O.FG) : (residueImage ρ O).FG := by
  apply Subalgebra.FG.map
  apply Subalgebra.fg_of_fg_map _ ξ.val Subtype.val_injective
  rw [Subalgebra.map_comap_eq_self (by rw [Subalgebra.range_val]; exact hOξ)]
  exact hO

theorem isFractionSubalgebra_residueImage (hB : SpecLocalizationProperties vk) {ξ O : Subalgebra vk.integer K} {ρ : ξ →ₐ[vk.integer] K'} (hρ : IsResidueMap ξ ρ) (hξ : ξ ∈ spec O) :
    IsFractionSubalgebra (residueImage ρ O) := by
  obtain ⟨-, hOξ, hfr⟩ := hB.spec_iff.1 hξ
  intro x
  obtain ⟨g, rfl⟩ := hρ.1 x
  obtain ⟨a, ha, b, hb, hbu, he⟩ := hfr g g.2
  have hb0 : ρ ⟨b, hOξ hb⟩ ≠ 0 := ne_zero_of_isUnitIn hρ hbu
  refine ⟨ρ ⟨a, hOξ ha⟩, Subalgebra.mem_map.2 ⟨_, ha, rfl⟩, ρ ⟨b, hOξ hb⟩, Subalgebra.mem_map.2 ⟨_, hb, rfl⟩,
    hb0, ?_⟩
  rw [eq_div_iff hb0, ← map_mul]
  congr 1
  apply Subtype.ext
  simp [he, div_mul_cancel₀ _ hbu.2.1]

theorem exists_ne_zero_mem_residueImageSet (hB : SpecLocalizationProperties vk) {ξ O : Subalgebra vk.integer K} {ρ : ξ →ₐ[vk.integer] K'} (hρ : IsResidueMap ξ ρ) (hξ : ξ ∈ spec O)
    {J : IdealSheaf vk K} {S : Set K} (hS : IsGeneratedOn O J S) (h1 : (1 : K) ∈ J ξ) : ∃ f ∈ residueImageSet ρ S, f ≠ 0 := by
  obtain ⟨hloc, hOξ, -⟩ := hB.spec_iff.1 hξ
  by_contra hc
  push Not at hc
  have hsub : S ⊆ nonunitsIn ξ := fun s hs =>
    ⟨hOξ (hS.1 hs), fun hu => ne_zero_of_isUnitIn hρ (f := ⟨s, hOξ (hS.1 hs)⟩) hu (hc _ ⟨_, hs, rfl⟩)⟩
  have : (1 : K) ∈ nonunitsIn ξ := by
    rw [← hB.nonU_add hloc]
    rw [hS.2 ξ hξ] at h1
    exact Submodule.span_mono hsub h1
  exact this.2 (isUnitIn_one ξ)

theorem isHomogeneous_of_mem_residueImageSet {j : ℕ} {G : TorusGrading vk K j} {ξ : Subalgebra vk.integer K} {ρ : ξ →ₐ[vk.integer] K'} {hρ : IsResidueMap ξ ρ}
    {hind : iSupIndep (imageGradingPiece G ξ ρ)}
    {hfr : ∀ x : K', ∃ a ∈ ⨆ l, imageGradingPiece G ξ ρ l, ∃ b ∈ ⨆ l, imageGradingPiece G ξ ρ l, b ≠ 0 ∧ x = a / b}
    {S : Set K} (hS : ∀ f ∈ S, IsHomogeneous G f) : ∀ z ∈ residueImageSet ρ S, IsHomogeneous (imageGrading G ξ ρ hρ hind hfr) z := by
  rintro z ⟨f, hf, rfl⟩
  obtain ⟨l, hl⟩ := hS _ hf
  exact ⟨l, (mem_imageGradingPiece_iff hρ).2 ⟨f, hl, rfl⟩⟩

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsResidueFrame
