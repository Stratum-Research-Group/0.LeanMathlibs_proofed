import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.LogRegularGaussCenters
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.LocalizationPreservesProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u
section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem dominates_refl (R : Subalgebra k K) : Dominates R R := ⟨le_rfl, subset_rfl⟩

theorem cl_self_eq_nonUnits (ξ : Subalgebra k K) : closureIdeal ξ ξ = nonUnitsIn ξ :=
  Set.ext fun _ => ⟨fun h => h.2 le_rfl, fun h => ⟨h.1, fun _ => h⟩⟩

theorem isOpenIn_self (hV : VarietyProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) : IsOpenIn X X :=
  ⟨subset_rfl, fun _ hR => hV.pt hX hR⟩

theorem isLocalSubalgebra_of_mem (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {R : Subalgebra k K}
    (hR : R ∈ X) : IsLocalSubalgebra R := by
  obtain ⟨A, -, hRA, -⟩ := hV.pt hX hR
  exact (hB.spec_iff.1 hRA).1

theorem isLocalSubalgebra_and_dominates_of_mem_normalizedBlowup (hB : SubalgebraSpecProperties k) {W : BirationalSpace k K} {J : IdealSheaf k K} {R : Subalgebra k K} (hR : R ∈ normalizedBlowup W J) :
    IsLocalSubalgebra R ∧ ∃ R₁ ∈ W, Dominates R R₁ := by
  obtain ⟨R₁, hR₁, j, -, -, A, -, hRA, hd⟩ := hR
  exact ⟨(hB.spec_iff.1 hRA).1, R₁, hR₁, hd⟩

theorem spanIn_spanIn_of_le {R₁ R : Subalgebra k K} (h : R₁ ≤ R) (S : Set K) : spanIn R (spanIn R₁ S) = spanIn R S := by
  unfold spanIn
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
        rw [this]; exact Submodule.smul_mem _ _ hx
  · exact Submodule.span_mono Submodule.subset_span

theorem one_mem_of_one_mem_spanIn_of_dominates (hB : SubalgebraSpecProperties k) {R R₀ : Subalgebra k K} {S : Set K} (hR : IsLocalSubalgebra R)
    (hd : Dominates R R₀) (hS : S ⊆ R₀) (hsp : spanIn R₀ S = S) (h1 : (1 : K) ∈ spanIn R S) :
    (1 : K) ∈ S := by
  by_contra hn
  have hsub : S ⊆ nonUnitsIn R := by
    intro f hf
    refine hd.2 ⟨hS hf, fun hu => hn ?_⟩
    rw [← hsp]
    have h2 : ((⟨f⁻¹, hu.2.2⟩ : R₀) • f : K) ∈ spanIn R₀ S :=
      Submodule.smul_mem _ _ (Submodule.subset_span hf)
    have h3 : ((⟨f⁻¹, hu.2.2⟩ : R₀) • f : K) = 1 := by
      show f⁻¹ * f = 1
      exact inv_mul_cancel₀ hu.2.1
    rwa [h3] at h2
  have h4 : spanIn R S ⊆ nonUnitsIn R := by
    rw [← hB.nonU_add hR]; exact fun x hx => Submodule.span_mono hsub hx
  exact (h4 h1).2 ⟨one_mem _, one_ne_zero, by simp⟩

theorem one_mem_of_one_mem_pullback_of_dominates (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {φ : IdealSheaf k K}
    (hφ : IsCoherentIdeal X φ) {R R₁ : Subalgebra k K} (hR : IsLocalSubalgebra R) (hR₁ : R₁ ∈ X) (hd : Dominates R R₁)
    (h1 : (1 : K) ∈ pullback X φ R) : (1 : K) ∈ φ R₁ := by
  rw [hI.pull_at hX hR₁ hR hd] at h1
  obtain ⟨hsub, hsp, -⟩ := hI.at_pt (isOpenIn_self hV hX) hφ hR₁
  exact one_mem_of_one_mem_spanIn_of_dominates hB hR hd hsub hsp h1

theorem exists_of_forall₂_of_mem_right {α β : Type*} {P : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ P l₁ l₂ → ∀ b ∈ l₂, ∃ a ∈ l₁, P a b
  | _, _, .nil, b, hb => by simp at hb
  | _, _, .cons h t, b, hb => by
      rcases List.mem_cons.1 hb with rfl | hb
      · exact ⟨_, by simp, h⟩
      · obtain ⟨a, ha, hP⟩ := exists_of_forall₂_of_mem_right t b hb
        exact ⟨a, List.mem_cons_of_mem _ ha, hP⟩

theorem exists_of_forall₂_of_mem_left {α β : Type*} {P : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ P l₁ l₂ → ∀ a ∈ l₁, ∃ b ∈ l₂, P a b
  | _, _, .nil, b, hb => by simp at hb
  | _, _, .cons h t, b, hb => by
      rcases List.mem_cons.1 hb with rfl | hb
      · exact ⟨_, by simp, h⟩
      · obtain ⟨a, ha, hP⟩ := exists_of_forall₂_of_mem_left t b hb
        exact ⟨a, List.mem_cons_of_mem _ ha, hP⟩
end
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.LocalizationPreservesProperties
