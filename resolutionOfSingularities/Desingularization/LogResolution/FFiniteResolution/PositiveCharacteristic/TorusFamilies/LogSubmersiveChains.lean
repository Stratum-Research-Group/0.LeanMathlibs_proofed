import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeFamily
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeChainLifts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

section
variable {α β : Type*}

theorem exists_list_forall₂ {P : α → β → Prop} : ∀ (l : List α), (∀ a ∈ l, ∃ b, P a b) →
    ∃ l' : List β, List.Forall₂ P l l'
  | [], _ => ⟨[], List.Forall₂.nil⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := h a (by simp)
    obtain ⟨l', hl'⟩ := exists_list_forall₂ l (fun x hx => h x (by simp [hx]))
    exact ⟨b :: l', List.Forall₂.cons hb hl'⟩

theorem exists_mem_left_of_forall₂ {P : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ P l l')
    {b : β} (hb : b ∈ l') : ∃ a ∈ l, P a b := by
  induction h with
  | nil => simp at hb
  | cons hab _ ih =>
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, by simp, hab⟩
    · obtain ⟨a, ha, h⟩ := ih hb
      exact ⟨a, by simp [ha], h⟩

theorem pairwise_of_forall₂ {P : α → β → Prop} {S : α → α → Prop} {S' : β → β → Prop} {l : List α}
    {l' : List β} (h : List.Forall₂ P l l') (hS : l.Pairwise S)
    (hT : ∀ a b a' b', P a a' → P b b' → S a b → S' a' b') : l'.Pairwise S' := by
  induction h with
  | nil => exact List.Pairwise.nil
  | cons hab hrest ih =>
    rw [List.pairwise_cons] at hS ⊢
    refine ⟨fun b' hb' => ?_, ih hS.2⟩
    obtain ⟨b, hb, hbb⟩ := exists_mem_left_of_forall₂ hrest hb'
    exact hT _ _ _ _ hab hbb (hS.1 b hb)
end

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem spanIn_image_spanIn (i : K →ₐ[k] K') {R : Subalgebra k K} {R' : Subalgebra k K'} (hle : R.map i ≤ R')
    (S : Set K) : spanIn R' (i '' spanIn R S) = spanIn R' (i '' S) := by
  apply le_antisymm
  · show ((Submodule.span R' (i '' spanIn R S) : Submodule R' K') : Set K') ⊆
      (Submodule.span R' (i '' S) : Set K')
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    change x ∈ Submodule.span R S at hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
    | zero => simp
    | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
    | smul r y _ hy =>
      have hr : i r ∈ R' := hle ⟨r, r.2, rfl⟩
      have : i (r • y) = (⟨i r, hr⟩ : R') • i y := by
        rw [Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul, map_mul]
      rw [this]
      exact Submodule.smul_mem _ _ hy
  · exact Submodule.span_mono (Set.image_mono Submodule.subset_span)

theorem isUnitIn_of_isUnitIn_map (i : K →ₐ[k] K') {R : Subalgebra k K} {x : K} (hx : x ∈ R)
    (h : IsUnitIn (R.map i) (i x)) : IsUnitIn R x := by
  obtain ⟨-, h0, hinv⟩ := h
  refine ⟨hx, fun hx0 => h0 (by simp [hx0]), ?_⟩
  rw [← map_inv₀] at hinv
  obtain ⟨y, hy, hyx⟩ := hinv
  have : y = x⁻¹ := (i : K →+* K').injective hyx
  exact this ▸ hy

theorem isUnitIn_of_dominates_map (i : K →ₐ[k] K') {R : Subalgebra k K} {R' : Subalgebra k K'} {x : K} (hx : x ∈ R)
    (hdom : Dominates R' (R.map i)) (h : IsUnitIn R' (i x)) : IsUnitIn R x := by
  by_contra hn
  have hnon : i x ∈ nonUnitsIn (R.map i) := ⟨⟨x, hx, rfl⟩, fun h' => hn (isUnitIn_of_isUnitIn_map i hx h')⟩
  exact (hdom.2 hnon).2 h

theorem isLogSubmersive_congr {π π' : IdealSheaf k K} {R : Subalgebra k K} {s : SeriesExpansion K} (h : π R = π' R) :
    IsLogSubmersive π R s ↔ IsLogSubmersive π' R s := by
  unfold IsLogSubmersive; rw [h]

theorem isLogRegular_of_isLogSubmersive {π : IdealSheaf k K} {R : Subalgebra k K} {s : SeriesExpansion K} (h : IsLogSubmersive π R s) : IsLogRegular π R := by
  obtain ⟨c, -⟩ := h; exact ⟨c⟩

theorem radius_eq_of_inducesFixingVariables {ι : Type} (i : K →ₐ[k] K') (v : ι → K') {p : LocalPresentation k K} {p' : LocalPresentation k K'} (h : InducesFixingVariables i v p p') :
    p'.T = i p.T := by
  obtain ⟨⟨_, _, ⟨_, hT⟩, _⟩, _⟩ := h
  simpa using hT
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeChainLifts
