import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.FieldOfDefinitionAdjoin
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.ChainCubeLifting
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K]
open Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.LinearRelationMap Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization

theorem exists_le_adjoin_constants {L₁ L₂ : Subfield K} (h₁ : IsFieldOfDefinition vk L₁) (h₂ : IsFieldOfDefinition vk L₂) :
    ∃ C : Finset k, L₂ ≤ Subfield.closure ((L₁ : Set K) ∪ algebraMap k K '' (C : Set k)) := by
  classical
  obtain ⟨S₂, hS₂⟩ := h₂.fg
  obtain ⟨C, -, hC⟩ := exists_isFieldOfDefinition_adjoin_constants_and_mem h₁ S₂
  obtain ⟨S₁, hS₁⟩ := h₁.fg
  refine ⟨C, ?_⟩
  rw [hS₂, Subfield.closure_le]
  rintro x (⟨e, he, rfl⟩ | hx)
  · have hmem : algebraMap k K e ∈ L₁ := by
      rw [hS₁]
      exact Subfield.subset_closure (Or.inl ⟨e, he, rfl⟩)
    exact Subfield.subset_closure (Or.inl hmem)
  · exact hC x hx

theorem exists_adjoin_constants_eq_and_isFieldOfDefinition {L₁ L₂ : Subfield K} (h₁ : IsFieldOfDefinition vk L₁) (h₂ : IsFieldOfDefinition vk L₂) :
    ∃ C : Finset k, Subfield.closure ((L₁ : Set K) ∪ algebraMap k K '' (C : Set k)) =
      Subfield.closure ((L₂ : Set K) ∪ algebraMap k K '' (C : Set k)) ∧
      IsFieldOfDefinition vk (Subfield.closure ((L₁ : Set K) ∪ algebraMap k K '' (C : Set k))) := by
  classical
  obtain ⟨C₁, hC₁⟩ := exists_le_adjoin_constants h₁ h₂
  obtain ⟨C₂, hC₂⟩ := exists_le_adjoin_constants h₂ h₁
  refine ⟨C₁ ∪ C₂, le_antisymm ?_ ?_, isFieldOfDefinition_adjoin_finset_constants h₁ _⟩
  · rw [Subfield.closure_le]
    rintro x (hx | ⟨a, ha, rfl⟩)
    · exact closure_union_image_mono L₂ Finset.subset_union_right (hC₂ hx)
    · exact Subfield.subset_closure (Or.inr ⟨a, ha, rfl⟩)
  · rw [Subfield.closure_le]
    rintro x (hx | ⟨a, ha, rfl⟩)
    · exact closure_union_image_mono L₁ Finset.subset_union_left (hC₁ hx)
    · exact Subfield.subset_closure (Or.inr ⟨a, ha, rfl⟩)

theorem coeff_mem_adjoin_constants_of_coeff_mem {σ : Type} (τ : K →ₐ[k] MvPowerSeries σ K) (h0 : ∀ f, constantCoeff (τ f) = f) {L : Subfield K}
    (hL : ∀ f ∈ L, ∀ d, coeff d (τ f) ∈ L) (C : Set k) :
    ∀ f ∈ Subfield.closure ((L : Set K) ∪ algebraMap k K '' C), ∀ d,
      coeff d (τ f) ∈ Subfield.closure ((L : Set K) ∪ algebraMap k K '' C) := by
  refine ChainLiftsToCube.coeff_mem_closure_of_coeff_generators_mem τ h0 _ fun x hx d => ?_
  classical
  rcases hx with hx | ⟨c', hc', rfl⟩
  · exact Subfield.subset_closure (Or.inl (hL x hx d))
  · rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply, coeff_C]
    split_ifs
    · exact Subfield.subset_closure (Or.inr ⟨c', hc', rfl⟩)
    · exact Subfield.zero_mem _

theorem commuteUpToSubstitutionOverSubfield_mono {K₀ K₁ : Subfield K} (h : K₀ ≤ K₁) {R : Subalgebra vk.integer K} {p q : LocalPresentation vk K}
    (hc : CommuteUpToSubstitutionOverSubfield K₀ R p q) : CommuteUpToSubstitutionOverSubfield K₁ R p q := by
  obtain ⟨g, h1, h2, h3⟩ := hc
  exact ⟨g, fun i => ⟨fun d => h ((h1 i).1 d), (h1 i).2⟩, h2, h3⟩

theorem commuteUpToSubstitution_of_commutesUpToSubstitutionOver {L : Subfield K} (hL : IsFieldOfDefinition vk L) {R : Subalgebra vk.integer K} {p q : LocalPresentation vk K}
    (hc : CommutesUpToSubstitutionOver L R p.τ q.τ) : CommuteUpToSubstitution R p q := by
  obtain ⟨g, h1, h2, h3⟩ := hc
  exact ⟨g, fun i => ⟨⟨L, hL, (h1 i).1⟩, (h1 i).2⟩, h2, h3⟩

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
