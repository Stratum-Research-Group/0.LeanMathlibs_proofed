import Desingularization.SemistableReduction.SeriesFamilies.LeadingCoeffIndependence
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.PairScaling
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_mem_of_forall₂_of_mem_right {α β : Type*} {P : α → β → Prop} {L : List α} {L' : List β}
    (h : List.Forall₂ P L L') : ∀ b ∈ L', ∃ a ∈ L, P a b := by
  induction h with
  | nil =>
    intro b hb
    simp at hb
  | cons hab _ ih =>
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨a', ha', hP⟩ := ih b hb
      exact ⟨a', List.mem_cons_of_mem _ ha', hP⟩

theorem isMember_of_isPresentationWordAt {j} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V : Desingularization.LogRegularModels.Model k K} (c : PresentationChain F V) {z : Subalgebra k K}
    {l : List (LocalPresentation k K)} (hl : c.IsPresentationWordAt z l) : ∀ p ∈ l, IsMember c z p := by
  obtain ⟨l', rfl, h2⟩ := hl
  intro p hp
  rcases List.mem_cons.1 hp with rfl | hp
  · exact Or.inl rfl
  · obtain ⟨m, hm, hpm⟩ := exists_mem_of_forall₂_of_mem_right h2 p hp
    exact Or.inr ⟨m, hm, hpm⟩

theorem spanIn_subset {R : Subalgebra k K} {S : Set K} (hS : S ⊆ R) : Desingularization.LogRegularModels.spanIn R S ⊆ R := by
  intro x hx
  unfold Desingularization.LogRegularModels.spanIn at hx
  refine Submodule.span_induction (fun y hy => hS hy) R.zero_mem
    (fun _ _ _ _ h1 h2 => R.add_mem h1 h2) (fun r y _ hy => ?_) hx
  show (r : K) * y ∈ R
  exact R.mul_mem r.2 hy

theorem spanIn_spanIn_of_le {R R' : Subalgebra k K} (h : R ≤ R') (S : Set K) :
    Desingularization.LogRegularModels.spanIn R' (Desingularization.LogRegularModels.spanIn R S) = Desingularization.LogRegularModels.spanIn R' S := by
  unfold Desingularization.LogRegularModels.spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    refine Submodule.span_induction (fun y hy => Submodule.subset_span hy)
      (Submodule.zero_mem _) (fun _ _ _ _ h1 h2 => Submodule.add_mem _ h1 h2)
      (fun r y _ hy => ?_) hx
    have := (Submodule.span R' S).smul_mem (⟨r, h r.2⟩ : R') hy
    exact this
  · exact Submodule.span_mono Submodule.subset_span

theorem dominates_trans {R₁ R₂ R₃ : Subalgebra k K} (h₁ : Desingularization.LogRegularModels.Dominates R₁ R₂) (h₂ : Desingularization.LogRegularModels.Dominates R₂ R₃) :
    Desingularization.LogRegularModels.Dominates R₁ R₃ := ⟨h₂.1.trans h₁.1, h₂.2.trans h₁.2⟩

end Desingularization.SemistableReduction.BallFamilies.PairScaling
