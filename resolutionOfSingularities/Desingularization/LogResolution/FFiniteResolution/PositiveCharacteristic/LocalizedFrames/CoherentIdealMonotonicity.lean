import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.CoeffStabilityIndependentOfBall
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.RoundCentersAgreeOnOverlap
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k : Type u} [Field k]

section
variable {K : Type u} [Field K] [Algebra k K]

theorem isCoherentIdeal_mono {W V : BirationalSpace k K} {J : IdealSheaf k K} (h : IsCoherentIdeal W J) (hV : V ⊆ W) : IsCoherentIdeal V J :=
  fun A hA hAV => h A hA (hAV.trans hV)

theorem isUnitIn_of_dominates {R R₁ : Subalgebra k K} (hd : Dominates R R₁) {f : K} (hf : IsUnitIn R₁ f) : IsUnitIn R f :=
  ⟨hd.1 hf.1, hf.2.1, hd.1 hf.2.2⟩

theorem hasCenter_of_dominates {w : SeminormPoint k K} {R R₁ : Subalgebra k K} (hw : w.HasCenterOn R) (hd : Dominates R R₁) :
    w.HasCenterOn R₁ := by
  refine ⟨hd.1.trans hw.1, fun f hf => ⟨(hw.2 f (hd.1 hf)).1, ?_⟩⟩
  rw [(hw.2 f (hd.1 hf)).2]
  constructor
  · intro h hu
    exact h (isUnitIn_of_dominates hd hu)
  · intro h hu
    exact (hd.2 ⟨hf, h⟩).2 hu

theorem radicalIn_mono {R : Subalgebra k K} {I I' : Set K} (h : I ⊆ spanIn R I') : radicalIn R I ⊆ radicalIn R I' := by
  rintro f ⟨hf, n, hn⟩
  refine ⟨hf, n, ?_⟩
  have hle : Submodule.span R I ≤ Submodule.span R I' := by
    rw [Submodule.span_le]
    exact h
  exact hle hn

theorem spanIn_spanIn (R : Subalgebra k K) (I : Set K) : spanIn R (spanIn R I) = spanIn R I := by
  simp [spanIn, Submodule.span_span]
end

theorem forall₂_exists_of_mem_right {α β : Type*} {P : α → β → Prop} {l₁ : List α} {l₂ : List β} (h : List.Forall₂ P l₁ l₂)
    {b : β} (hb : b ∈ l₂) : ∃ a ∈ l₁, P a b := by
  induction h with
  | nil => simp at hb
  | cons hab _ ih =>
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, hP⟩ := ih hb
      exact ⟨a, List.mem_cons_of_mem _ ha, hP⟩

theorem forall₂_exists_of_mem_left {α β : Type*} {P : α → β → Prop} {l₁ : List α} {l₂ : List β} (h : List.Forall₂ P l₁ l₂)
    {a : α} (ha : a ∈ l₁) : ∃ b ∈ l₂, P a b := by
  induction h with
  | nil => simp at ha
  | cons hab _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨b, hb, hP⟩ := ih ha
      exact ⟨b, List.mem_cons_of_mem _ hb, hP⟩

variable [Desingularization.LogResolution.FFiniteCharPos k]

theorem isLocalSubalgebra_of_mem_variety (L : CommutativeAlgebraHypotheses k) {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W)
    {R : Subalgebra k K} (hR : R ∈ W) : BirationalSubalgebras.IsLocalSubalgebra R := by
  obtain ⟨A, -, hRA, -⟩ := L.var.pt hW hR
  exact (L.base.spec_iff.1 hRA).1

theorem pullback_self_eq_spanIn (L : CommutativeAlgebraHypotheses k) {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W)
    {R : Subalgebra k K} (hR : R ∈ W) (J : IdealSheaf k K) : pullback W J R = spanIn R (J R) := by
  have hloc := isLocalSubalgebra_of_mem_variety L hW hR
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

theorem isOpenIn_setOf_dominates_map (L : CommutativeAlgebraHypotheses k) {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K')
    {X X' W' : BirationalSpace k K'} (hX : IsNormalSeparatedVariety X) (hX' : IsOpenIn X' W') {V W : BirationalSpace k K} (hV : IsOpenIn V W) :
    IsOpenIn {z | z ∈ X ∧ z ∈ X' ∧ ∃ y ∈ V, Dominates z (y.map i)} X := by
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
  have hloc := BallPresentationCoeffInvariant.isLocalSubalgebra_comap i (isLocalSubalgebra_of_mem_variety L hX hRX)
  have hle' : Ay ≤ R.comap i := fun x hx => hRle (Subalgebra.mem_map.2 ⟨x, hx, rfl⟩)
  obtain ⟨y', ⟨hy'A, hdom⟩, -⟩ := L.base.centre hloc hle'
  exact ⟨y', hAyV hy'A, BallPresentationCoeffInvariant.dominates_map_of_dominates_comap i hdom⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.RoundCentersAgreeOnOverlap
