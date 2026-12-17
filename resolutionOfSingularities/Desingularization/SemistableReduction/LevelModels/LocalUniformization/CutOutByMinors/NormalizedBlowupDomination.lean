import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.GoodCenterHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.LocalizationPreservesStructure
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
universe u
section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem dominates_refl (R : Subalgebra vk.integer K) : Dominates R R := ⟨le_rfl, subset_rfl⟩

theorem closureIdeal_self (ξ : Subalgebra vk.integer K) : closureIdeal ξ ξ = nonunitsIn ξ :=
  Set.ext fun _ => ⟨fun h => h.2 le_rfl, fun h => ⟨h.1, fun _ => h⟩⟩

theorem isOpenSubspace_self (hV : VarietyProperties vk) {X : ModelSpace vk K} (hX : IsSeparatedVariety X) : IsOpenSubspace X X :=
  ⟨subset_rfl, fun _ hR => hV.pt hX hR⟩

theorem isLocalSubalgebra_of_mem_variety (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) {X : ModelSpace vk K} (hX : IsSeparatedVariety X) {R : Subalgebra vk.integer K}
    (hR : R ∈ X) : IsLocalSubalgebra R := by
  obtain ⟨A, -, hRA, -⟩ := hV.pt hX hR
  exact (hB.spec_iff.1 hRA).1

theorem isLocalSubalgebra_and_dominates_of_mem_normalizedBlowup (hB : SpecLocalizationProperties vk) {W : ModelSpace vk K} {J : IdealSheaf vk K} {R : Subalgebra vk.integer K} (hR : R ∈ normalizedBlowup W J) :
    IsLocalSubalgebra R ∧ ∃ R₁ ∈ W, Dominates R R₁ := by
  obtain ⟨R₁, hR₁, j, -, -, A, -, hRA, hd⟩ := hR
  exact ⟨(hB.spec_iff.1 hRA).1, R₁, hR₁, hd⟩

theorem span_span_of_le {R₁ R : Subalgebra vk.integer K} (h : R₁ ≤ R) (S : Set K) : span R (span R₁ S) = span R S := by
  unfold span
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    rw [SetLike.mem_coe] at hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul a x _ hx =>
        have : (a • x : K) = ((⟨a, h a.2⟩ : R) • x : K) := rfl
        rw [this]
        exact Submodule.smul_mem _ _ hx
  · exact Submodule.span_mono Submodule.subset_span

theorem one_mem_of_one_mem_span_of_dominates (hB : SpecLocalizationProperties vk) {R R₀ : Subalgebra vk.integer K} {S : Set K} (hR : IsLocalSubalgebra R)
    (hd : Dominates R R₀) (hS : S ⊆ R₀) (hsp : span R₀ S = S) (h1 : (1 : K) ∈ span R S) :
    (1 : K) ∈ S := by
  by_contra hn
  have hsub : S ⊆ nonunitsIn R := by
    intro f hf
    refine hd.2 ⟨hS hf, fun hu => hn ?_⟩
    rw [← hsp]
    have h2 : ((⟨f⁻¹, hu.2.2⟩ : R₀) • f : K) ∈ span R₀ S :=
      Submodule.smul_mem _ _ (Submodule.subset_span hf)
    have h3 : ((⟨f⁻¹, hu.2.2⟩ : R₀) • f : K) = 1 := by
      show f⁻¹ * f = 1
      exact inv_mul_cancel₀ hu.2.1
    rwa [h3] at h2
  have h4 : span R S ⊆ nonunitsIn R := by
    rw [← hB.nonU_add hR]
    exact fun x hx => Submodule.span_mono hsub hx
  exact (h4 h1).2 ⟨one_mem _, one_ne_zero, by simp⟩

theorem one_mem_of_one_mem_pullback_of_dominates (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hI : IdealSheafProperties vk) {X : ModelSpace vk K} (hX : IsSeparatedVariety X) {φ : IdealSheaf vk K}
    (hφ : IsCoherentIdealSheaf X φ) {R R₁ : Subalgebra vk.integer K} (hR : IsLocalSubalgebra R) (hR₁ : R₁ ∈ X) (hd : Dominates R R₁)
    (h1 : (1 : K) ∈ pullback X φ R) : (1 : K) ∈ φ R₁ := by
  rw [hI.pull_at hX hR₁ hR hd] at h1
  obtain ⟨hsub, hsp, -⟩ := hI.at_pt (isOpenSubspace_self hV hX) hφ hR₁
  exact one_mem_of_one_mem_span_of_dominates hB hR hd hsub hsp h1

theorem forall₂_exists_of_mem_right {α β : Type*} {P : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ P l₁ l₂ → ∀ b ∈ l₂, ∃ a ∈ l₁, P a b
  | _, _, .nil, b, hb => by simp at hb
  | _, _, .cons h t, b, hb => by
      rcases List.mem_cons.1 hb with rfl | hb
      · exact ⟨_, by simp, h⟩
      · obtain ⟨a, ha, hP⟩ := forall₂_exists_of_mem_right t b hb
        exact ⟨a, List.mem_cons_of_mem _ ha, hP⟩

theorem forall₂_exists_of_mem_left {α β : Type*} {P : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ P l₁ l₂ → ∀ a ∈ l₁, ∃ b ∈ l₂, P a b
  | _, _, .nil, b, hb => by simp at hb
  | _, _, .cons h t, b, hb => by
      rcases List.mem_cons.1 hb with rfl | hb
      · exact ⟨_, by simp, h⟩
      · obtain ⟨a, ha, hP⟩ := forall₂_exists_of_mem_left t b hb
        exact ⟨a, List.mem_cons_of_mem _ ha, hP⟩
end
end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.LocalizationPreservesStructure
