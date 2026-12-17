import Desingularization.SemistableReduction.SncBlowups.GaussPointPrincipalizationDefs
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.SingularLocusIdeals.LocalizationPreserves
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.SingularLocusIdeals
universe u
section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem dominates_refl (R : Subalgebra k K) : Desingularization.LogRegularModels.Dominates R R := ⟨le_rfl, subset_rfl⟩

theorem closureIdeal_self (ξ : Subalgebra k K) : closureIdeal ξ ξ = Desingularization.LogRegularModels.nonUnits ξ :=
  Set.ext fun _ => ⟨fun h => h.2 le_rfl, fun h => ⟨h.1, fun _ => h⟩⟩

theorem isOpenSubspace_self (hV : NormalVarietyProperties k) {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) : Desingularization.LogRegularModels.IsOpenSubspace X X :=
  ⟨subset_rfl, fun _ hR => hV.pt hX hR⟩

theorem isLocalSubalgebra_of_mem_of_isNormalVariety (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) {R : Subalgebra k K}
    (hR : R ∈ X) : IsLocalSubalgebra R := by
  obtain ⟨A, -, hRA, -⟩ := hV.pt hX hR
  exact (hB.spec_iff.1 hRA).1

theorem isLocalSubalgebra_and_dominates_of_mem_normalizedBlowup (hB : SubalgebraSpectrumProperties k) {W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (hR : R ∈ Desingularization.LogRegularModels.normalizedBlowup W J) :
    IsLocalSubalgebra R ∧ ∃ R₁ ∈ W, Desingularization.LogRegularModels.Dominates R R₁ := by
  obtain ⟨R₁, hR₁, j, -, -, A, -, hRA, hd⟩ := hR
  exact ⟨(hB.spec_iff.1 hRA).1, R₁, hR₁, hd⟩

theorem spanIn_spanIn_of_le {R₁ R : Subalgebra k K} (h : R₁ ≤ R) (S : Set K) : Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.spanIn R₁ S) = Desingularization.LogRegularModels.spanIn R S := by
  unfold Desingularization.LogRegularModels.spanIn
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
        have e : (a • x : K) = ((⟨a, h a.2⟩ : R) • x : K) := rfl
        rw [e]
        exact Submodule.smul_mem _ _ hx
  · exact Submodule.span_mono Submodule.subset_span

theorem one_mem_of_one_mem_spanIn_of_dominates (hB : SubalgebraSpectrumProperties k) {R R₀ : Subalgebra k K} {S : Set K} (hR : IsLocalSubalgebra R)
    (hd : Desingularization.LogRegularModels.Dominates R R₀) (hS : S ⊆ R₀) (hsp : Desingularization.LogRegularModels.spanIn R₀ S = S) (h1 : (1 : K) ∈ Desingularization.LogRegularModels.spanIn R S) :
    (1 : K) ∈ S := by
  by_contra hn
  have hsub : S ⊆ Desingularization.LogRegularModels.nonUnits R := by
    intro f hf
    refine hd.2 ⟨hS hf, fun hu => hn ?_⟩
    rw [← hsp]
    have h2 : ((⟨f⁻¹, hu.2.2⟩ : R₀) • f : K) ∈ Desingularization.LogRegularModels.spanIn R₀ S :=
      Submodule.smul_mem _ _ (Submodule.subset_span hf)
    have h3 : ((⟨f⁻¹, hu.2.2⟩ : R₀) • f : K) = 1 := by
      show f⁻¹ * f = 1
      exact inv_mul_cancel₀ hu.2.1
    rwa [h3] at h2
  have h4 : Desingularization.LogRegularModels.spanIn R S ⊆ Desingularization.LogRegularModels.nonUnits R := by
    rw [← hB.nonU_add hR]
    exact fun x hx => Submodule.span_mono hsub hx
  exact (h4 h1).2 ⟨one_mem _, one_ne_zero, by simp⟩

theorem one_mem_of_one_mem_pullback_of_dominates (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) {φ : Desingularization.LogRegularModels.IdealSheaf k K}
    (hφ : Desingularization.LogRegularModels.IsCoherentIdeal X φ) {R R₁ : Subalgebra k K} (hR : IsLocalSubalgebra R) (hR₁ : R₁ ∈ X) (hd : Desingularization.LogRegularModels.Dominates R R₁)
    (h1 : (1 : K) ∈ Desingularization.LogRegularModels.pullback X φ R) : (1 : K) ∈ φ R₁ := by
  rw [hI.pull_at hX hR₁ hR hd] at h1
  obtain ⟨hsub, hsp, -⟩ := hI.at_pt (isOpenSubspace_self hV hX) hφ hR₁
  exact one_mem_of_one_mem_spanIn_of_dominates hB hR hd hsub hsp h1

theorem exists_mem_of_forall₂_of_mem_right {α β : Type*} {P : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ P l₁ l₂ → ∀ b ∈ l₂, ∃ a ∈ l₁, P a b
  | _, _, .nil, b, hb => by simp at hb
  | _, _, .cons h t, b, hb => by
      rcases List.mem_cons.1 hb with rfl | hb
      · exact ⟨_, by simp, h⟩
      · obtain ⟨a, ha, hP⟩ := exists_mem_of_forall₂_of_mem_right t b hb
        exact ⟨a, List.mem_cons_of_mem _ ha, hP⟩

theorem exists_mem_of_forall₂_of_mem_left {α β : Type*} {P : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ P l₁ l₂ → ∀ a ∈ l₁, ∃ b ∈ l₂, P a b
  | _, _, .nil, b, hb => by simp at hb
  | _, _, .cons h t, b, hb => by
      rcases List.mem_cons.1 hb with rfl | hb
      · exact ⟨_, by simp, h⟩
      · obtain ⟨a, ha, hP⟩ := exists_mem_of_forall₂_of_mem_left t b hb
        exact ⟨a, List.mem_cons_of_mem _ ha, hP⟩
end
end Desingularization.SemistableReduction.SingularLocusIdeals.LocalizationPreserves
