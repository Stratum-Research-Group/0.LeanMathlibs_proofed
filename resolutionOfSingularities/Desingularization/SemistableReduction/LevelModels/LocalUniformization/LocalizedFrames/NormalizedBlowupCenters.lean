import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.LocalizationTransport
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
namespace LocalizationProperties
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem hasCenter_of_dominates {K : Type u} [Field K] [Algebra k K] {w : GlobalPrincipalization.SeminormPoint vk K} {R R₀ : Subalgebra vk.integer K}
    (hc : w.HasCenter R) (hd : Dominates R R₀) : w.HasCenter R₀ := by
  refine ⟨hd.1.trans hc.1, fun f hf => ⟨(hc.2 f (hd.1 hf)).1, ?_⟩⟩
  rw [(hc.2 f (hd.1 hf)).2]
  constructor
  · intro hu hu0; exact hu ⟨hd.1 hu0.1, hu0.2.1, hd.1 hu0.2.2⟩
  · intro hn hu; exact (hd.2 ⟨hf, hn⟩).2 hu

theorem idealNorm_congr {K : Type u} [Field K] [Algebra k K] {W : ModelSpace vk K} {J J' : IdealSheaf vk K}
    (h : ∀ R ∈ W, J R = J' R) (w : GlobalPrincipalization.SeminormPoint vk K) : idealNorm W J w = idealNorm W J' w := by
  unfold idealNorm
  congr 1
  ext t
  constructor
  · rintro ⟨R, hR, hc, f, hf, rfl⟩; exact ⟨R, hR, hc, f, h R hR ▸ hf, rfl⟩
  · rintro ⟨R, hR, hc, f, hf, rfl⟩; exact ⟨R, hR, hc, f, (h R hR).symm ▸ hf, rfl⟩

theorem stabilizesIdeal_right_of_forall₂ {K : Type u} [Field K] [Algebra k K] {V V' W : ModelSpace vk K} {M : List (PresentationFamily V)}
    {M' : List (PresentationFamily V')} (hl : List.Forall₂ (fun (m : PresentationFamily V) (m' : PresentationFamily V') => ∀ R ∈ W, m'.presentationsAt R = m.presentationsAt R) M M')
    (J : IdealSheaf vk K) : (∀ m ∈ M, m.StabilizesIdeal W J) → ∀ m' ∈ M', m'.StabilizesIdeal W J := by
  induction hl with
  | nil => intro _ m' hm'; simp at hm'
  | cons hab _ ih =>
    intro h m' hm'
    rcases List.mem_cons.1 hm' with rfl | hm'
    · intro R hR p hp f hf
      rw [hab R hR] at hp
      exact h _ List.mem_cons_self R hR p hp f hf
    · exact ih (fun m hm => h m (List.mem_cons_of_mem _ hm)) m' hm'

theorem stabilizesIdeal_left_of_forall₂ {K : Type u} [Field K] [Algebra k K] {V V' W : ModelSpace vk K} {M : List (PresentationFamily V)}
    {M' : List (PresentationFamily V')} (hl : List.Forall₂ (fun (m : PresentationFamily V) (m' : PresentationFamily V') => ∀ R ∈ W, m'.presentationsAt R = m.presentationsAt R) M M')
    (J : IdealSheaf vk K) : (∀ m' ∈ M', m'.StabilizesIdeal W J) → ∀ m ∈ M, m.StabilizesIdeal W J := by
  induction hl with
  | nil => intro _ m hm; simp at hm
  | cons hab _ ih =>
    intro h m hm
    rcases List.mem_cons.1 hm with rfl | hm
    · intro R hR p hp f hf
      rw [← hab R hR] at hp
      exact h _ List.mem_cons_self R hR p hp f hf
    · exact ih (fun m hm => h m (List.mem_cons_of_mem _ hm)) m hm

theorem radical_subset_radical_integralClosureIdeal (hI : CommutativeAlgebra.IntegralClosureOfIdealProperties vk) {K : Type u} [Field K] [Algebra k K] {R : Subalgebra vk.integer K} {S : Set K} :
    radical R S ⊆ radical R (integralClosureIdeal R S) := by
  rintro f ⟨hf, n, hn⟩
  refine ⟨hf, n, ?_⟩
  rw [hI.span.1]
  exact hI.span.2.2.1 hn

theorem mem_radical_of_mem_span {K : Type u} [Field K] [Algebra k K] {R : Subalgebra vk.integer K} {S : Set K} {f : K}
    (hR : f ∈ R) (hf : f ∈ span R S) : f ∈ radical R S :=
  ⟨hR, 1, by rw [pow_one]; exact hf⟩

theorem normalizedBlowup_dominating_hasCenter_iff (hP : CommutativeAlgebra.ValuationPointProperties vk) {K : Type u} [Field K] [Algebra k K] {N V : ModelSpace vk K} (hN : IsSeparatedVariety N)
    (hVN : V ⊆ N) {w : GlobalPrincipalization.SeminormPoint vk K} (hw : ∃ R₁ ∈ V, w.HasCenter R₁) (P : IdealSheaf vk K) (R : Subalgebra vk.integer K) :
    ((R ∈ normalizedBlowup N P ∧ ∃ R₀ ∈ V, Dominates R R₀) ∧ w.HasCenter R) ↔ (R ∈ normalizedBlowup N P ∧ w.HasCenter R) := by
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1, ?_⟩, h2⟩
    obtain ⟨R₂, hR₂, -, -, -, -, -, -, hd⟩ := h1
    obtain ⟨R₁, hR₁, hc₁⟩ := hw
    have := hP.cen_uniq hN (hVN hR₁) hR₂ hc₁ (hasCenter_of_dominates h2 hd)
    exact ⟨R₂, this ▸ hR₁, hd⟩

end LocalizationProperties
