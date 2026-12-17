import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RestrictedFamilyStable
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RestrictedFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

lemma exists_forall₂_of_forall_exists {α β : Type*} {R : α → β → Prop} :
    ∀ (l : List α), (∀ a ∈ l, ∃ b, R a b) → ∃ l' : List β, List.Forall₂ R l l'
  | [], _ => ⟨[], List.Forall₂.nil⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := h a List.mem_cons_self
    obtain ⟨l', hl'⟩ := exists_forall₂_of_forall_exists l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    exact ⟨b :: l', List.Forall₂.cons hb hl'⟩

lemma exists_mem_of_forall₂_of_mem {α β : Type*} {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l')
    {b : β} (hb : b ∈ l') : ∃ a ∈ l, R a b := by
  induction h with
  | nil => simp at hb
  | cons hab _ ih =>
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, h⟩ := ih hb
      exact ⟨a, List.mem_cons_of_mem _ ha, h⟩

lemma pairwise_of_forall₂ {α β : Type*} {R : α → β → Prop} {P : α → α → Prop} {P' : β → β → Prop}
    {l : List α} {l' : List β} (h : List.Forall₂ R l l') (hp : l.Pairwise P)
    (himp : ∀ a b a' b', R a a' → R b b' → P a b → P' a' b') : l'.Pairwise P' := by
  induction h with
  | nil => exact List.Pairwise.nil
  | cons hab hl ih =>
    rw [List.pairwise_cons] at hp ⊢
    refine ⟨fun b' hb' => ?_, ih hp.2⟩
    obtain ⟨b, hb, hbb⟩ := exists_mem_of_forall₂_of_mem hl hb'
    exact himp _ _ _ _ hab hbb (hp.1 b hb)

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma logSubmersive_congr {π₁ π₂ : IdealSheaf k K} {R : Subalgebra k K} {s : SeriesExpansion K} (h : π₁ R = π₂ R)
    (hs : IsLogSubmersive π₁ R s) : IsLogSubmersive π₂ R s := by
  unfold IsLogSubmersive at *
  rw [← h]
  exact hs

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RestrictedFamilies
