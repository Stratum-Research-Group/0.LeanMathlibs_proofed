import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LocalDominatingModels.BallCoeffsIndependentOfNeighborhood
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes.RoundTransportsToOverlap
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BallFamilies
universe u
variable {k : Type u} [Field k]

section
variable {K : Type u} [Field K] [Algebra k K]

theorem isCoherentIdeal_mono {W V : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} (h : Desingularization.LogRegularModels.IsCoherentIdeal W J) (hV : V ⊆ W) : Desingularization.LogRegularModels.IsCoherentIdeal V J :=
  fun A hA hAV => h A hA (hAV.trans hV)

theorem isUnitIn_of_dominates {R R₁ : Subalgebra k K} (hd : Desingularization.LogRegularModels.Dominates R R₁) {f : K} (hf : Desingularization.LogRegularModels.IsUnitIn R₁ f) : Desingularization.LogRegularModels.IsUnitIn R f :=
  ⟨hd.1 hf.1, hf.2.1, hd.1 hf.2.2⟩

theorem hasCenter_of_dominates {w : Desingularization.LogRegularModels.SeminormPoint k K} {R R₁ : Subalgebra k K} (hw : w.HasCenter R) (hd : Desingularization.LogRegularModels.Dominates R R₁) :
    w.HasCenter R₁ := by
  refine ⟨hd.1.trans hw.1, fun f hf => ⟨(hw.2 f (hd.1 hf)).1, ?_⟩⟩
  rw [(hw.2 f (hd.1 hf)).2]
  constructor
  · intro h hu
    exact h (isUnitIn_of_dominates hd hu)
  · intro h hu
    exact (hd.2 ⟨hf, h⟩).2 hu

theorem radical_mono {R : Subalgebra k K} {I I' : Set K} (h : I ⊆ Desingularization.LogRegularModels.spanIn R I') : Desingularization.LogRegularModels.radical R I ⊆ Desingularization.LogRegularModels.radical R I' := by
  rintro f ⟨hf, n, hn⟩
  refine ⟨hf, n, ?_⟩
  have hle : Submodule.span R I ≤ Submodule.span R I' := by
    rw [Submodule.span_le]; exact h
  exact hle hn

theorem spanIn_spanIn (R : Subalgebra k K) (I : Set K) : Desingularization.LogRegularModels.spanIn R (Desingularization.LogRegularModels.spanIn R I) = Desingularization.LogRegularModels.spanIn R I := by
  simp [Desingularization.LogRegularModels.spanIn, Submodule.span_span]
end

theorem exists_mem_left_of_forall₂ {α β : Type*} {P : α → β → Prop} {l₁ : List α} {l₂ : List β} (h : List.Forall₂ P l₁ l₂)
    {b : β} (hb : b ∈ l₂) : ∃ a ∈ l₁, P a b := by
  induction h with
  | nil => simp at hb
  | cons hab _ ih =>
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, hP⟩ := ih hb
      exact ⟨a, List.mem_cons_of_mem _ ha, hP⟩

theorem exists_mem_right_of_forall₂ {α β : Type*} {P : α → β → Prop} {l₁ : List α} {l₂ : List β} (h : List.Forall₂ P l₁ l₂)
    {a : α} (ha : a ∈ l₁) : ∃ b ∈ l₂, P a b := by
  induction h with
  | nil => simp at ha
  | cons hab _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨b, hb, hP⟩ := ih ha
      exact ⟨b, List.mem_cons_of_mem _ hb, hP⟩

variable [Desingularization.PerfectBaseField k]

theorem isLocalSubalgebra_of_mem_of_isNormalVariety (L : LocalAlgebraInputs k) {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W)
    {R : Subalgebra k K} (hR : R ∈ W) : BirationalAlgebra.IsLocalSubalgebra R := by
  obtain ⟨A, -, hRA, -⟩ := L.var.pt hW hR
  exact (L.base.spec_iff.1 hRA).1

theorem pullback_apply_of_mem (L : LocalAlgebraInputs k) {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W)
    {R : Subalgebra k K} (hR : R ∈ W) (J : Desingularization.LogRegularModels.IdealSheaf k K) : Desingularization.LogRegularModels.pullback W J R = Desingularization.LogRegularModels.spanIn R (J R) := by
  have hloc := isLocalSubalgebra_of_mem_of_isNormalVariety L hW hR
  have hs : {f | ∃ R₀ ∈ W, Desingularization.LogRegularModels.Dominates R R₀ ∧ f ∈ J R₀} = J R := by
    ext f
    constructor
    · rintro ⟨R₀, hR₀, hd, hf⟩
      have hEq : R = R₀ := L.var.dom_eq hW hR hR₀ hloc ⟨le_rfl, subset_rfl⟩ hd
      rwa [hEq]
    · intro hf
      exact ⟨R, hR, ⟨le_rfl, subset_rfl⟩, hf⟩
  unfold Desingularization.LogRegularModels.pullback
  rw [hs]

theorem isOpenSubspace_setOf_mem_inter_dominates_map (L : LocalAlgebraInputs k) {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K')
    {X X' W' : Desingularization.LogRegularModels.Model k K'} (hX : Desingularization.LogRegularModels.IsNormalVariety X) (hX' : Desingularization.LogRegularModels.IsOpenSubspace X' W') {V W : Desingularization.LogRegularModels.Model k K} (hV : Desingularization.LogRegularModels.IsOpenSubspace V W) :
    Desingularization.LogRegularModels.IsOpenSubspace {z | z ∈ X ∧ z ∈ X' ∧ ∃ y ∈ V, Desingularization.LogRegularModels.Dominates z (y.map i)} X := by
  refine ⟨fun z hz => hz.1, ?_⟩
  rintro z ⟨hzX, hzX', y, hyV, hd⟩
  obtain ⟨Ay, hAy, hyA, hAyV⟩ := hV.2 y hyV
  have hU := (L.var.above hX (hAy.1.map i)).1
  have hUX' := L.var.inter hU hX'
  have hle : Ay.map i ≤ z :=
    (Subalgebra.map_mono (L.base.spec_iff.1 hyA).2.1).trans hd.1
  obtain ⟨A', hA', hzA', hA'sub⟩ := hUX'.2 z ⟨⟨hzX, hle⟩, hzX'⟩
  refine ⟨A', hA', hzA', fun R hR => ?_⟩
  obtain ⟨⟨hRX, hRle⟩, hRX'⟩ := hA'sub hR
  refine ⟨hRX, hRX', ?_⟩
  have hloc := BallPresentationCoeffsIndependent.isLocalSubalgebra_comap i (isLocalSubalgebra_of_mem_of_isNormalVariety L hX hRX)
  have hle' : Ay ≤ R.comap i := fun x hx => hRle (Subalgebra.mem_map.2 ⟨x, hx, rfl⟩)
  obtain ⟨y', ⟨hy'A, hdom⟩, -⟩ := L.base.centre hloc hle'
  exact ⟨y', hAyV hy'A, BallPresentationCoeffsIndependent.dominates_map_of_dominates_comap i hdom⟩

end Desingularization.SemistableReduction.Cubes.RoundTransportsToOverlap
