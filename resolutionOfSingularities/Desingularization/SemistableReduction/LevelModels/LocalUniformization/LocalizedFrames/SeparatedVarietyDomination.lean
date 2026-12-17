import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.BallPresentationIndependence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.RoundCompatibleOnOverlap
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

section
variable {K : Type u} [Field K] [Algebra k K]

theorem isCoherentIdealSheaf_of_subset {W V : ModelSpace vk K} {J : IdealSheaf vk K} (h : IsCoherentIdealSheaf W J) (hV : V ⊆ W) : IsCoherentIdealSheaf V J :=
  fun A hA hAV => h A hA (hAV.trans hV)

theorem isUnitIn_of_dominates {R R₁ : Subalgebra vk.integer K} (hd : Dominates R R₁) {f : K} (hf : IsUnitIn R₁ f) : IsUnitIn R f :=
  ⟨hd.1 hf.1, hf.2.1, hd.1 hf.2.2⟩

theorem hasCenter_of_dominates {w : SeminormPoint vk K} {R R₁ : Subalgebra vk.integer K} (hw : w.HasCenter R) (hd : Dominates R R₁) :
    w.HasCenter R₁ := by
  refine ⟨hd.1.trans hw.1, fun f hf => ⟨(hw.2 f (hd.1 hf)).1, ?_⟩⟩
  rw [(hw.2 f (hd.1 hf)).2]
  constructor
  · intro h hu
    exact h (isUnitIn_of_dominates hd hu)
  · intro h hu
    exact (hd.2 ⟨hf, h⟩).2 hu

theorem radical_subset_of_subset_span {R : Subalgebra vk.integer K} {I I' : Set K} (h : I ⊆ span R I') : radical R I ⊆ radical R I' := by
  rintro f ⟨hf, n, hn⟩
  refine ⟨hf, n, ?_⟩
  have hle : Submodule.span R I ≤ Submodule.span R I' := by
    rw [Submodule.span_le]
    exact h
  exact hle hn

theorem span_span (R : Subalgebra vk.integer K) (I : Set K) : span R (span R I) = span R I := by
  exact congrArg SetLike.coe (Submodule.span_eq _)
end

theorem exists_of_forall₂_of_mem_right {α β : Type*} {P : α → β → Prop} {l₁ : List α} {l₂ : List β} (h : List.Forall₂ P l₁ l₂)
    {b : β} (hb : b ∈ l₂) : ∃ a ∈ l₁, P a b := by
  induction h with
  | nil => simp at hb
  | cons hab _ ih =>
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, hP⟩ := ih hb
      exact ⟨a, List.mem_cons_of_mem _ ha, hP⟩

theorem exists_of_forall₂_of_mem_left {α β : Type*} {P : α → β → Prop} {l₁ : List α} {l₂ : List β} (h : List.Forall₂ P l₁ l₂)
    {a : α} (ha : a ∈ l₁) : ∃ b ∈ l₂, P a b := by
  induction h with
  | nil => simp at ha
  | cons hab _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨b, hb, hP⟩ := ih ha
      exact ⟨b, List.mem_cons_of_mem _ hb, hP⟩

variable [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem isLocalSubalgebra_of_mem_of_isSeparatedVariety (L : AlgebraicLemmas vk) {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K} (hW : IsSeparatedVariety W)
    {R : Subalgebra vk.integer K} (hR : R ∈ W) : CommutativeAlgebra.IsLocalSubalgebra R := by
  obtain ⟨A, -, hRA, -⟩ := L.var.pt hW hR
  exact (L.base.spec_iff.1 hRA).1

theorem pullback_eq_span_of_mem (L : AlgebraicLemmas vk) {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K} (hW : IsSeparatedVariety W)
    {R : Subalgebra vk.integer K} (hR : R ∈ W) (J : IdealSheaf vk K) : pullback W J R = span R (J R) := by
  have hloc := isLocalSubalgebra_of_mem_of_isSeparatedVariety L hW hR
  have hs : {f | ∃ R₀ ∈ W, Dominates R R₀ ∧ f ∈ J R₀} = J R := by
    ext f
    constructor
    · rintro ⟨R₀, hR₀, hd, hf⟩
      have hEq : R = R₀ := L.var.dom_eq hW hR hR₀ hloc ⟨le_rfl, subset_rfl⟩ hd
      rwa [hEq]
    · intro hf
      exact ⟨R, hR, ⟨le_rfl, subset_rfl⟩, hf⟩
  unfold pullback
  rw [hs]

theorem isOpenSubspace_setOf_mem_dominates_map (L : AlgebraicLemmas vk) {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K')
    {X X' W' : ModelSpace vk K'} (hX : IsSeparatedVariety X) (hX' : IsOpenSubspace X' W') {V W : ModelSpace vk K} (hV : IsOpenSubspace V W) :
    IsOpenSubspace {z | z ∈ X ∧ z ∈ X' ∧ ∃ y ∈ V, Dominates z (y.map (i.restrictScalars vk.integer))} X := by
  refine ⟨fun z hz => hz.1, ?_⟩
  rintro z ⟨hzX, hzX', y, hyV, hd⟩
  obtain ⟨Ay, hAy, hyA, hAyV⟩ := hV.2 y hyV
  have hU := (L.var.above hX (hAy.1.map (i.restrictScalars vk.integer))).1
  have hUX' := L.var.inter hU hX'
  have hle : Ay.map (i.restrictScalars vk.integer) ≤ z :=
    (Subalgebra.map_mono (L.base.spec_iff.1 hyA).2.1).trans hd.1
  obtain ⟨A', hA', hzA', hA'sub⟩ := hUX'.2 z ⟨⟨hzX, hle⟩, hzX'⟩
  refine ⟨A', hA', hzA', fun R hR => ?_⟩
  obtain ⟨⟨hRX, hRle⟩, hRX'⟩ := hA'sub hR
  refine ⟨hRX, hRX', ?_⟩
  have hloc := BallPresentationCoeffsIndependent.isLocalSubalgebra_comap i (isLocalSubalgebra_of_mem_of_isSeparatedVariety L hX hRX)
  have hle' : Ay ≤ R.comap (i.restrictScalars vk.integer) := fun x hx => hRle (Subalgebra.mem_map.2 ⟨x, hx, rfl⟩)
  obtain ⟨y', ⟨hy'A, hdom⟩, -⟩ := L.base.centre hloc hle'
  exact ⟨y', hAyV hy'A, BallPresentationCoeffsIndependent.dominates_map_of_dominates_comap i hdom⟩

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.RoundCompatibleOnOverlap
