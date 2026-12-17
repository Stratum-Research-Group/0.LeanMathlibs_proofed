import Desingularization.SemistableReduction.LocalDominatingModels.FrameTransport
namespace Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
namespace LocalizationProperties
variable {k : Type u} [Field k]

theorem hasCenter_of_dominates {K : Type u} [Field K] [Algebra k K] {w : Desingularization.LogRegularModels.SeminormPoint k K} {R R₀ : Subalgebra k K}
    (hc : w.HasCenter R) (hd : Desingularization.LogRegularModels.Dominates R R₀) : w.HasCenter R₀ := by
  refine ⟨hd.1.trans hc.1, fun f hf => ⟨(hc.2 f (hd.1 hf)).1, ?_⟩⟩
  rw [(hc.2 f (hd.1 hf)).2]
  constructor
  · intro hu hu0; exact hu ⟨hd.1 hu0.1, hu0.2.1, hd.1 hu0.2.2⟩
  · intro hn hu; exact (hd.2 ⟨hf, hn⟩).2 hu

theorem idealNorm_congr {K : Type u} [Field K] [Algebra k K] {W : Desingularization.LogRegularModels.Model k K} {J J' : Desingularization.LogRegularModels.IdealSheaf k K}
    (h : ∀ R ∈ W, J R = J' R) (w : Desingularization.LogRegularModels.SeminormPoint k K) : Desingularization.LogRegularModels.idealNorm W J w = Desingularization.LogRegularModels.idealNorm W J' w := by
  unfold Desingularization.LogRegularModels.idealNorm
  congr 1
  ext t
  constructor
  · rintro ⟨R, hR, hc, f, hf, rfl⟩; exact ⟨R, hR, hc, f, h R hR ▸ hf, rfl⟩
  · rintro ⟨R, hR, hc, f, hf, rfl⟩; exact ⟨R, hR, hc, f, (h R hR).symm ▸ hf, rfl⟩

theorem forall_stable_of_forall_stable_left {K : Type u} [Field K] [Algebra k K] {V V' W : Desingularization.LogRegularModels.Model k K} {M : List (PresentationFamily V)}
    {M' : List (PresentationFamily V')} (hl : List.Forall₂ (fun (m : PresentationFamily V) (m' : PresentationFamily V') => ∀ R ∈ W, m'.presentationsAt R = m.presentationsAt R) M M')
    (J : Desingularization.LogRegularModels.IdealSheaf k K) : (∀ m ∈ M, m.IsStable W J) → ∀ m' ∈ M', m'.IsStable W J := by
  induction hl with
  | nil => intro _ m' hm'; simp at hm'
  | cons hab _ ih =>
    intro h m' hm'
    rcases List.mem_cons.1 hm' with rfl | hm'
    · intro R hR p hp f hf
      rw [hab R hR] at hp
      exact h _ List.mem_cons_self R hR p hp f hf
    · exact ih (fun m hm => h m (List.mem_cons_of_mem _ hm)) m' hm'

theorem forall_stable_of_forall_stable_right {K : Type u} [Field K] [Algebra k K] {V V' W : Desingularization.LogRegularModels.Model k K} {M : List (PresentationFamily V)}
    {M' : List (PresentationFamily V')} (hl : List.Forall₂ (fun (m : PresentationFamily V) (m' : PresentationFamily V') => ∀ R ∈ W, m'.presentationsAt R = m.presentationsAt R) M M')
    (J : Desingularization.LogRegularModels.IdealSheaf k K) : (∀ m' ∈ M', m'.IsStable W J) → ∀ m ∈ M, m.IsStable W J := by
  induction hl with
  | nil => intro _ m hm; simp at hm
  | cons hab _ ih =>
    intro h m hm
    rcases List.mem_cons.1 hm with rfl | hm
    · intro R hR p hp f hf
      rw [← hab R hR] at hp
      exact h _ List.mem_cons_self R hR p hp f hf
    · exact ih (fun m hm => h m (List.mem_cons_of_mem _ hm)) m hm

theorem rad_subset_rad_integralClosure (hI : BirationalAlgebra.IntegralClosureProperties k) {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {S : Set K} :
    Desingularization.LogRegularModels.radical R S ⊆ Desingularization.LogRegularModels.radical R (Desingularization.LogRegularModels.integralClosureIdeal R S) := by
  rintro f ⟨hf, n, hn⟩
  refine ⟨hf, n, ?_⟩
  rw [hI.span.1]
  exact hI.span.2.2.1 hn

theorem mem_rad_of_mem_spanIn {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {S : Set K} {f : K}
    (hR : f ∈ R) (hf : f ∈ Desingularization.LogRegularModels.spanIn R S) : f ∈ Desingularization.LogRegularModels.radical R S :=
  ⟨hR, 1, by rw [pow_one]; exact hf⟩

theorem hasCenter_normalizedBlowup_dominates_iff (hP : BirationalAlgebra.SeminormPointProperties k) {K : Type u} [Field K] [Algebra k K] {N V : Desingularization.LogRegularModels.Model k K} (hN : Desingularization.LogRegularModels.IsNormalVariety N)
    (hVN : V ⊆ N) {w : Desingularization.LogRegularModels.SeminormPoint k K} (hw : ∃ R₁ ∈ V, w.HasCenter R₁) (P : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) :
    ((R ∈ Desingularization.LogRegularModels.normalizedBlowup N P ∧ ∃ R₀ ∈ V, Desingularization.LogRegularModels.Dominates R R₀) ∧ w.HasCenter R) ↔ (R ∈ Desingularization.LogRegularModels.normalizedBlowup N P ∧ w.HasCenter R) := by
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1, ?_⟩, h2⟩
    obtain ⟨R₂, hR₂, -, -, -, -, -, -, hd⟩ := h1
    obtain ⟨R₁, hR₁, hc₁⟩ := hw
    have := hP.cen_uniq hN (hVN hR₁) hR₂ hc₁ (hasCenter_of_dominates h2 hd)
    exact ⟨R₂, this ▸ hR₁, hd⟩

end LocalizationProperties

end Desingularization.SemistableReduction.Cubes
