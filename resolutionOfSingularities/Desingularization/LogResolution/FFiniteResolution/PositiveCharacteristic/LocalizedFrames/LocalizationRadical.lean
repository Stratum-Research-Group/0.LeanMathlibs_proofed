import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.LocalizedFrame
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
namespace LocalizationProperties
variable {k : Type u} [Field k]

theorem hasCenter_of_dominates {K : Type u} [Field K] [Algebra k K] {w : GlobalPresentations.SeminormPoint k K} {R R₀ : Subalgebra k K}
    (hc : w.HasCenterOn R) (hd : Dominates R R₀) : w.HasCenterOn R₀ := by
  refine ⟨hd.1.trans hc.1, fun f hf => ⟨(hc.2 f (hd.1 hf)).1, ?_⟩⟩
  rw [(hc.2 f (hd.1 hf)).2]
  constructor
  · intro hu hu0
    exact hu ⟨hd.1 hu0.1, hu0.2.1, hd.1 hu0.2.2⟩
  · intro hn hu
    exact (hd.2 ⟨hf, hn⟩).2 hu

theorem idealNorm_congr {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} {J J' : IdealSheaf k K}
    (h : ∀ R ∈ W, J R = J' R) (w : GlobalPresentations.SeminormPoint k K) : idealNorm W J w = idealNorm W J' w := by
  unfold idealNorm
  congr 1
  ext t
  constructor
  · rintro ⟨R, hR, hc, f, hf, rfl⟩
    exact ⟨R, hR, hc, f, h R hR ▸ hf, rfl⟩
  · rintro ⟨R, hR, hc, f, hf, rfl⟩
    exact ⟨R, hR, hc, f, (h R hR).symm ▸ hf, rfl⟩

theorem forall_stable_right_of_forall₂ {K : Type u} [Field K] [Algebra k K] {V V' W : BirationalSpace k K} {M : List (PresentationFamily V)}
    {M' : List (PresentationFamily V')} (hl : List.Forall₂ (fun (m : PresentationFamily V) (m' : PresentationFamily V') => ∀ R ∈ W, m'.presentationsAt R = m.presentationsAt R) M M')
    (J : IdealSheaf k K) : (∀ m ∈ M, m.StabilizesIdeal W J) → ∀ m' ∈ M', m'.StabilizesIdeal W J := by
  induction hl with
  | nil => intro _ m' hm'; simp at hm'
  | cons hab _ ih =>
    intro h m' hm'
    rcases List.mem_cons.1 hm' with rfl | hm'
    · intro R hR p hp f hf
      rw [hab R hR] at hp
      exact h _ List.mem_cons_self R hR p hp f hf
    · exact ih (fun m hm => h m (List.mem_cons_of_mem _ hm)) m' hm'

theorem forall_stable_left_of_forall₂ {K : Type u} [Field K] [Algebra k K] {V V' W : BirationalSpace k K} {M : List (PresentationFamily V)}
    {M' : List (PresentationFamily V')} (hl : List.Forall₂ (fun (m : PresentationFamily V) (m' : PresentationFamily V') => ∀ R ∈ W, m'.presentationsAt R = m.presentationsAt R) M M')
    (J : IdealSheaf k K) : (∀ m' ∈ M', m'.StabilizesIdeal W J) → ∀ m ∈ M, m.StabilizesIdeal W J := by
  induction hl with
  | nil => intro _ m hm; simp at hm
  | cons hab _ ih =>
    intro h m hm
    rcases List.mem_cons.1 hm with rfl | hm
    · intro R hR p hp f hf
      rw [← hab R hR] at hp
      exact h _ List.mem_cons_self R hR p hp f hf
    · exact ih (fun m hm => h m (List.mem_cons_of_mem _ hm)) m hm

theorem radical_subset_radical_integralClosure (hI : BirationalSubalgebras.IntegralClosureProperties k) {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {S : Set K} :
    radicalIn R S ⊆ radicalIn R (integralClosureIdeal R S) := by
  rintro f ⟨hf, n, hn⟩
  refine ⟨hf, n, ?_⟩
  rw [hI.span.1]
  exact hI.span.2.2.1 hn

theorem mem_radical_of_mem_spanIn {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {S : Set K} {f : K}
    (hR : f ∈ R) (hf : f ∈ spanIn R S) : f ∈ radicalIn R S :=
  ⟨hR, 1, by rw [pow_one]; exact hf⟩

theorem mem_normalizedBlowup_dominates_and_hasCenter_iff (hP : BirationalSubalgebras.ValuativePointProperties k) {K : Type u} [Field K] [Algebra k K] {N V : BirationalSpace k K} (hN : IsNormalSeparatedVariety N)
    (hVN : V ⊆ N) {w : GlobalPresentations.SeminormPoint k K} (hw : ∃ R₁ ∈ V, w.HasCenterOn R₁) (P : IdealSheaf k K) (R : Subalgebra k K) :
    ((R ∈ normalizedBlowup N P ∧ ∃ R₀ ∈ V, Dominates R R₀) ∧ w.HasCenterOn R) ↔ (R ∈ normalizedBlowup N P ∧ w.HasCenterOn R) := by
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1, ?_⟩, h2⟩
    obtain ⟨R₂, hR₂, -, -, -, -, -, -, hd⟩ := h1
    obtain ⟨R₁, hR₁, hc₁⟩ := hw
    have := hP.cen_uniq hN (hVN hR₁) hR₂ hc₁ (hasCenter_of_dominates h2 hd)
    exact ⟨R₂, this ▸ hR₁, hd⟩

end LocalizationProperties
