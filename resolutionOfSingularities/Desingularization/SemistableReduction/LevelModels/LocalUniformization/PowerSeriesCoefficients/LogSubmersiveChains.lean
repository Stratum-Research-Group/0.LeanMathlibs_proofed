import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeLifting
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ChainLiftsToCube
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

section
variable {α β : Type*}

theorem exists_forall₂ {P : α → β → Prop} : ∀ (l : List α), (∀ a ∈ l, ∃ b, P a b) →
    ∃ l' : List β, List.Forall₂ P l l'
  | [], _ => ⟨[], List.Forall₂.nil⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := h a (by simp)
    obtain ⟨l', hl'⟩ := exists_forall₂ l (fun x hx => h x (by simp [hx]))
    exact ⟨b :: l', List.Forall₂.cons hb hl'⟩

theorem forall₂_mem_right {P : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ P l l')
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
    obtain ⟨b, hb, hbb⟩ := forall₂_mem_right hrest hb'
    exact hT _ _ _ _ hab hbb (hS.1 b hb)
end

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem span_image_span_of_map_le (i : K →ₐ[k] K') {R : Subalgebra vk.integer K} {R' : Subalgebra vk.integer K'} (hle : R.map (i.restrictScalars vk.integer) ≤ R')
    (S : Set K) : span R' (i '' span R S) = span R' (i '' S) := by
  apply le_antisymm
  · show ((Submodule.span R' (i '' span R S) : Submodule R' K') : Set K') ⊆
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

theorem isUnitIn_of_isUnitIn_map (i : K →ₐ[k] K') {R : Subalgebra vk.integer K} {x : K} (hx : x ∈ R)
    (h : IsUnitIn (R.map (i.restrictScalars vk.integer)) (i x)) : IsUnitIn R x := by
  obtain ⟨-, h0, hinv⟩ := h
  refine ⟨hx, fun hx0 => h0 (by simp [hx0]), ?_⟩
  rw [← map_inv₀] at hinv
  obtain ⟨y, hy, hyx⟩ := hinv
  have : y = x⁻¹ := (i : K →+* K').injective hyx
  exact this ▸ hy

theorem isUnitIn_of_dominates_map (i : K →ₐ[k] K') {R : Subalgebra vk.integer K} {R' : Subalgebra vk.integer K'} {x : K} (hx : x ∈ R)
    (hdom : Dominates R' (R.map (i.restrictScalars vk.integer))) (h : IsUnitIn R' (i x)) : IsUnitIn R x := by
  by_contra hn
  have hnon : i x ∈ nonunitsIn (R.map (i.restrictScalars vk.integer)) := ⟨⟨x, hx, rfl⟩, fun h' => hn (isUnitIn_of_isUnitIn_map i hx h')⟩
  exact (hdom.2 hnon).2 h

theorem logSubmersive_congr {π π' : IdealSheaf vk K} {R : Subalgebra vk.integer K} {s : PowerSeriesExpansion K} (h : π R = π' R) :
    LogSubmersive π R s ↔ LogSubmersive π' R s := by
  unfold LogSubmersive; rw [h]

theorem hasLogCoordinates_of_logSubmersive {π : IdealSheaf vk K} {R : Subalgebra vk.integer K} {s : PowerSeriesExpansion K} (h : LogSubmersive π R s) : HasLogCoordinates π R := by
  obtain ⟨c, -⟩ := h; exact ⟨c⟩

theorem radius_eq_of_extendsPresentationFixingVars {ι : Type} (i : K →ₐ[k] K') (v : ι → K') {p : LocalPresentation vk K} {p' : LocalPresentation vk K'} (h : ExtendsPresentationFixingVars i v p p') :
    p'.T = i p.T := by
  obtain ⟨⟨_, _, ⟨_, hT⟩, _⟩, _⟩ := h
  simpa using hT
end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ChainLiftsToCube
