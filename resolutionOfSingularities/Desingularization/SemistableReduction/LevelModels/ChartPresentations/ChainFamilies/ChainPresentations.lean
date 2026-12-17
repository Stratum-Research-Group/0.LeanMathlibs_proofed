import Desingularization.SemistableReduction.SeriesFamilies.PresentationsAt
import Desingularization.SemistableReduction.SeriesFamilies.PresentationChains
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.ChainFamilies.StableChains
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChartFamily
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChainLifting
import Desingularization.SemistableReduction.Patching.SncChartsAndGluing
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.GlobalPresentations.LogBlowupsAndTaylorIdeals
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.CentersOnNormalizedBlowups.SemistableReductionHypotheses
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability.ChainFamilyProperties
open Desingularization.SemistableReduction Desingularization
open Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallFamilies.PresentationChainWordProperties
open Desingularization.SemistableReduction.BallPresentations hiding PresentationChain PresentationChain.CodimLE PresentationChain.IsGaussPoint PresentationChain.IsStable PresentationChain.IsPresentationWordAt ChainLiftsToBlowup CodimLEBlowupAndUnitIdeal PresentationFamily PresentationFamily.presentationsAt PresentationFamily.IsStable PresentationFamily.IsStrictlyStable GaussPointUnique GaussPointSeparation StableIdealClosureProperties
open Desingularization.SemistableReduction.BlowupFamilies.PresentationChain
open Desingularization.SemistableReduction.BirationalAlgebra
open Desingularization.SemistableReduction.BallFamilies hiding PresentationChainWordProperties PresentationChainWordProperties.radius_eq_and_numVars_eq PresentationChainWordProperties.presentationsAt_eq_of_dominates PresentationChainWordProperties.mem_presentationsAt_iff PresentationChainWordProperties.exists_reparametrization_of_mem_presentationsAt PresentationChainWordProperties.dominates_refl PresentationChainWordProperties.dominates_trans PresentationChainWordProperties.forall₂_and_of_forall_mem PresentationChainWordProperties.exists_of_forall₂_of_mem_left PresentationChainWordProperties.exists_forall₂_of_forall_exists PresentationChainWordProperties.pairwise_of_forall₂ PresentationChainWordProperties.exists_of_forall₂_of_mem_right PresentationChainWordProperties.forall₂_exists_common_of_forall₂ PresentationChainWordProperties.isLocalSubalgebra_of_mem PresentationChainWordProperties.preservesCoeffs_of_mem_presentationsAt ChainLiftsToBlowupOpen IsEquivariant GaussPointGenerizationProperties IsStable IsInvariantPoint ChainLiftsToEquivariant IsMember IsStrictlyStable SamePresentations StableIdealSheafProperties
open Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability
universe u

theorem forall₂_exists_right_of_mem {α β : Type*} {r : α → β → Prop} {L : List α} {L' : List β} (h : List.Forall₂ r L L') {a : α}
    (ha : a ∈ L) : ∃ b ∈ L', r a b := by
  induction h with
  | nil => simp at ha
  | @cons x y xs ys hxy _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨y, List.mem_cons.mpr (Or.inl rfl), hxy⟩
    · obtain ⟨b, hb, h⟩ := ih ha
      exact ⟨b, List.mem_cons.mpr (Or.inr hb), h⟩

theorem forall₂_exists_left_of_mem {α β : Type*} {r : α → β → Prop} {L : List α} {L' : List β} (h : List.Forall₂ r L L') {b : β}
    (hb : b ∈ L') : ∃ a ∈ L, r a b := by
  induction h with
  | nil => simp at hb
  | @cons x y xs ys hxy _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨x, List.mem_cons.mpr (Or.inl rfl), hxy⟩
    · obtain ⟨a, ha, h⟩ := ih hb
      exact ⟨a, List.mem_cons.mpr (Or.inr ha), h⟩

theorem exists_forall₂_of_forall_exists {α β : Type*} {r : α → β → Prop} : ∀ (L : List α), (∀ a ∈ L, ∃ b, r a b) →
    ∃ L' : List β, List.Forall₂ r L L'
  | [], _ => ⟨[], List.Forall₂.nil⟩
  | a :: L, h => by
    obtain ⟨b, hb⟩ := h a (List.mem_cons.mpr (Or.inl rfl))
    obtain ⟨L', hL'⟩ := exists_forall₂_of_forall_exists L (fun x hx => h x (List.mem_cons.mpr (Or.inr hx)))
    exact ⟨b :: L', List.Forall₂.cons hb hL'⟩

theorem pairwise_of_forall₂ {α β : Type*} {r : α → β → Prop} {P : α → α → Prop} {Q : β → β → Prop}
    (hPQ : ∀ a a' b b', r a b → r a' b' → P a a' → Q b b') {L : List α} {L' : List β}
    (h : List.Forall₂ r L L') (hP : L.Pairwise P) : L'.Pairwise Q := by
  induction h with
  | nil => exact List.Pairwise.nil
  | @cons x y xs ys hxy hr ih =>
    rw [List.pairwise_cons] at hP ⊢
    refine ⟨fun b hb => ?_, ih hP.2⟩
    obtain ⟨a, ha, hab⟩ := forall₂_exists_left_of_mem hr hb
    exact hPQ x a y b hxy hab (hP.1 a ha)

theorem forall₂_exists_common_left {α β γ : Type*} {r1 : α → β → Prop} {r2 : α → γ → Prop} {L : List α} {L1 : List β}
    {L2 : List γ} (h1 : List.Forall₂ r1 L L1) (h2 : List.Forall₂ r2 L L2) :
    List.Forall₂ (fun b c => ∃ a, r1 a b ∧ r2 a c) L1 L2 := by
  induction h1 generalizing L2 with
  | nil => cases h2; exact List.Forall₂.nil
  | @cons x y xs ys hxy _ ih =>
    cases h2 with
    | cons hxz hr => exact List.Forall₂.cons ⟨x, hxy, hxz⟩ (ih hr)

theorem forall₂_and_of_forall_mem {α β : Type*} {r : α → β → Prop} {P : α → Prop} {Q : β → Prop} {L1 : List α} {L2 : List β}
    (h : List.Forall₂ r L1 L2) (hP : ∀ a ∈ L1, P a) (hQ : ∀ b ∈ L2, Q b) :
    List.Forall₂ (fun a b => P a ∧ Q b ∧ r a b) L1 L2 := by
  induction h with
  | nil => exact List.Forall₂.nil
  | @cons x y xs ys hxy _ ih =>
    exact List.Forall₂.cons ⟨hP x (List.mem_cons.mpr (Or.inl rfl)), hQ y (List.mem_cons.mpr (Or.inl rfl)), hxy⟩
      (ih (fun a ha => hP a (List.mem_cons.mpr (Or.inr ha))) (fun b hb => hQ b (List.mem_cons.mpr (Or.inr hb))))

variable {k : Type u} [Field k]
section
variable {K : Type u} [Field K] [Algebra k K]

theorem dominates_refl (R : Subalgebra k K) : Desingularization.LogRegularModels.Dominates R R := ⟨le_rfl, subset_rfl⟩

theorem dominates_trans {R S T : Subalgebra k K} (h1 : Desingularization.LogRegularModels.Dominates T S) (h2 : Desingularization.LogRegularModels.Dominates S R) : Desingularization.LogRegularModels.Dominates T R :=
  ⟨le_trans h2.1 h1.1, subset_trans h2.2 h1.2⟩

theorem isLocalSubalgebra_of_mem (hB : SubalgebraSpectrumProperties k) (hVar : NormalVarietyProperties k) {W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) {R : Subalgebra k K}
    (hR : R ∈ W) : IsLocalSubalgebra R := by
  obtain ⟨A, -, hA, -⟩ := hVar.pt hW hR
  exact (hB.spec_iff.mp hA).1

theorem mem_presAt_iff (hB : SubalgebraSpectrumProperties k) (hVar : NormalVarietyProperties k) {V W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) (hVW : V ⊆ W)
    (m : ChartFamily V) {R : Subalgebra k K} {p : LocalPresentation k K} (hR : R ∈ W) :
    p ∈ m.presAt R ↔ ∃ i, p = m.p i ∧ R ∈ Desingularization.LogRegularModels.spec (m.A i) := by
  constructor
  · rintro ⟨i, rfl, R₀, hR₀, hd⟩
    have hR₀W : R₀ ∈ W := hVW ((m.chart i).2.1 hR₀)
    have h := hVar.dom_eq hW hR hR₀W (isLocalSubalgebra_of_mem hB hVar hW hR) (dominates_refl R) hd
    exact ⟨i, rfl, by rw [h]; exact hR₀⟩
  · rintro ⟨i, rfl, hi⟩
    exact ⟨i, rfl, R, hi, dominates_refl R⟩

theorem presAt_eq_of_dominates (hVar : NormalVarietyProperties k) {V W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) (hVW : V ⊆ W)
    (m : ChartFamily V) {R S : Subalgebra k K} (hR : R ∈ W) (hS : IsLocalSubalgebra S) (hd : Desingularization.LogRegularModels.Dominates S R) :
    m.presAt S = m.presAt R := by
  ext p
  constructor
  · rintro ⟨i, rfl, R₀, hR₀, hd0⟩
    have hR₀W : R₀ ∈ W := hVW ((m.chart i).2.1 hR₀)
    have h := hVar.dom_eq hW hR hR₀W hS hd hd0
    exact ⟨i, rfl, R, by rw [h]; exact hR₀, dominates_refl R⟩
  · rintro ⟨i, rfl, R₀, hR₀, hd0⟩
    exact ⟨i, rfl, R₀, hR₀, dominates_trans hd hd0⟩

theorem exists_isReparametrization_of_mem_presAt (hB : SubalgebraSpectrumProperties k) (hVar : NormalVarietyProperties k) {V : Desingularization.LogRegularModels.Model k K} (hV : Desingularization.LogRegularModels.IsNormalVariety V) (m : ChartFamily V)
    {R : Subalgebra k K} {p p' : LocalPresentation k K} (hR : R ∈ V) (hvt : R ∈ m.vt) (hp : p ∈ m.presAt R) (hp' : p' ∈ m.presAt R) :
    p.T = p'.T ∧ ∃ c, IsReparametrization R c ∧ ∀ f, p'.τ f = subst c (p.τ f) := by
  obtain ⟨i, rfl, hi⟩ := (mem_presAt_iff hB hVar hV subset_rfl m hR).mp hp
  obtain ⟨l, rfl, hl⟩ := (mem_presAt_iff hB hVar hV subset_rfl m hR).mp hp'
  obtain ⟨⟨hT, -⟩, h⟩ := m.compat i l R ⟨hi, hl⟩
  exact ⟨hT, h hvt⟩

theorem radius_eq_and_numVars_eq (hB : SubalgebraSpectrumProperties k) {V : Desingularization.LogRegularModels.Model k K} (m : ChartFamily V) (i l : m.ι) :
    (m.p i).T = (m.p l).T ∧ (m.p i).N = (m.p l).N := by
  have hi : (⊤ : Subalgebra k K) ∈ Desingularization.LogRegularModels.spec (m.A i) := hB.top (m.chart i).1.2.1
  have hl : (⊤ : Subalgebra k K) ∈ Desingularization.LogRegularModels.spec (m.A l) := hB.top (m.chart l).1.2.1
  exact (m.compat i l ⊤ ⟨hi, hl⟩).1

theorem preservesCoeffs_of_mem_presAt (hB : SubalgebraSpectrumProperties k) (hVar : NormalVarietyProperties k) (hK : CoeffPreservationProperties k) {V W : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W) (hVW : V ⊆ W)
    (m : ChartFamily V) {R : Subalgebra k K} {p : LocalPresentation k K} (hR : R ∈ W) (hp : p ∈ m.presAt R) :
    PreservesCoeffs p.τ R ∧ p.T ∈ R ∧ p.IsGroupLaw := by
  obtain ⟨i, rfl, hi⟩ := (mem_presAt_iff hB hVar hW hVW m hR).mp hp
  obtain ⟨-, -, halg, hgrp⟩ := m.chart i
  obtain ⟨hk, hT⟩ := hK.kalg halg
  have hloc := (hB.spec_iff.mp hi).2
  exact ⟨hK.kloc (m.p i).τ (m.p i).id0 hk hloc, hloc.1 hT, hgrp⟩

end
end Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability.ChainFamilyProperties
