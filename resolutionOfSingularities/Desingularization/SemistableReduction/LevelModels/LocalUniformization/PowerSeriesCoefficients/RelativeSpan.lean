import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CoefficientsInSubfield
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HomogenizationCoeffs
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem exists_mem_of_forall₂_of_mem {α β : Type*} {P : α → β → Prop} {L : List α} {L' : List β}
    (h : List.Forall₂ P L L') : ∀ b ∈ L', ∃ a ∈ L, P a b := by
  induction h with
  | nil => intro b hb; simp at hb
  | cons hab _ ih =>
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨a', ha', hP⟩ := ih b hb
      exact ⟨a', List.mem_cons_of_mem _ ha', hP⟩

theorem mem_of_isPresentationWordAt {j} {F : EquivariantVarietyWithBoundary vk K j} {V : ModelSpace vk K} (c : PresentationChain F V) {z : Subalgebra vk.integer K}
    {l : List (LocalPresentation vk K)} (hl : c.IsPresentationWordAt z l) : ∀ p ∈ l, IsMember c z p := by
  obtain ⟨l', rfl, h2⟩ := hl
  intro p hp
  rcases List.mem_cons.1 hp with rfl | hp
  · exact Or.inl rfl
  · obtain ⟨m, hm, hpm⟩ := exists_mem_of_forall₂_of_mem h2 p hp
    exact Or.inr ⟨m, hm, hpm⟩

theorem spanIn_subset {R : Subalgebra vk.integer K} {S : Set K} (hS : S ⊆ R) : span R S ⊆ R := by
  intro x hx
  unfold span at hx
  refine Submodule.span_induction (fun y hy => hS hy) R.zero_mem
    (fun _ _ _ _ h1 h2 => R.add_mem h1 h2) (fun r y _ hy => ?_) hx
  show (r : K) * y ∈ R
  exact R.mul_mem r.2 hy

theorem spanIn_spanIn_of_le {R R' : Subalgebra vk.integer K} (h : R ≤ R') (S : Set K) :
    span R' (span R S) = span R' S := by
  unfold span
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    refine Submodule.span_induction (fun y hy => Submodule.subset_span hy) (Submodule.zero_mem _)
      (fun _ _ _ _ h1 h2 => Submodule.add_mem _ h1 h2) (fun r y _ hy => ?_) hx
    have := (Submodule.span R' S).smul_mem (⟨r, h r.2⟩ : R') hy
    exact this
  · exact Submodule.span_mono Submodule.subset_span

theorem dominates_trans {R₁ R₂ R₃ : Subalgebra vk.integer K} (h₁ : Dominates R₁ R₂) (h₂ : Dominates R₂ R₃) :
    Dominates R₁ R₃ := ⟨h₂.1.trans h₁.1, h₂.2.trans h₁.2⟩

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HomogenizationCoeffs
