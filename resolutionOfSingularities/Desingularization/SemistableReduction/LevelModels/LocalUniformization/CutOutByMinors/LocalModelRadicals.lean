import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.GaussPointLocalStructure
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.StableSncRefinement
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ModelAtPoint
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u

lemma forall₂_exists_of_mem_left {α β : Type*} {r : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ r l₁ l₂ → ∀ a ∈ l₁, ∃ b ∈ l₂, r a b
  | _, _, .nil, a, ha => by simp at ha
  | _, _, .cons h t, a, ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, by simp, h⟩
    · obtain ⟨b, hb, h'⟩ := forall₂_exists_of_mem_left t a ha
      exact ⟨b, List.mem_cons_of_mem _ hb, h'⟩

lemma forall₂_exists_of_mem_right {α β : Type*} {r : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ r l₁ l₂ → ∀ b ∈ l₂, ∃ a ∈ l₁, r a b
  | _, _, .nil, b, hb => by simp at hb
  | _, _, .cons h t, b, hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, by simp, h⟩
    · obtain ⟨a, ha, h'⟩ := forall₂_exists_of_mem_right t b hb
      exact ⟨a, List.mem_cons_of_mem _ ha, h'⟩

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

lemma isOpenSubspace_self (hV : VarietyProperties vk) {X : ModelSpace vk K} (hX : IsSeparatedVariety X) : IsOpenSubspace X X :=
  ⟨subset_rfl, fun _ hR => hV.pt hX hR⟩

lemma isLocalSubalgebra_of_mem_variety (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) {X : ModelSpace vk K} (hX : IsSeparatedVariety X) {R : Subalgebra vk.integer K} (hR : R ∈ X) :
    CommutativeAlgebra.IsLocalSubalgebra R := by
  obtain ⟨A, -, hRA, -⟩ := hV.pt hX hR
  exact (hB.spec_iff.1 hRA).1

lemma dominates_refl (R : Subalgebra vk.integer K) : Dominates R R := ⟨le_rfl, subset_rfl⟩

lemma mem_iff_of_same_torus {j : ℕ} {F F' : EquivariantVarietyWithBoundary vk K j} {V V' : ModelSpace vk K} {c : PresentationChain F V} {c' : PresentationChain F' V'}
    (ht : c'.tor = c.tor) (hs : SamePresentations c c') {R : Subalgebra vk.integer K} (hR : R ∈ V') {p : LocalPresentation vk K} :
    IsMember c' R p ↔ IsMember c R p := by
  constructor
  · rintro (rfl | ⟨m', hm', hp⟩)
    · exact Or.inl ht
    · obtain ⟨m, hm, h⟩ := forall₂_exists_of_mem_right hs m' hm'
      exact Or.inr ⟨m, hm, (h R hR) ▸ hp⟩
  · rintro (rfl | ⟨m, hm, hp⟩)
    · exact Or.inl ht.symm
    · obtain ⟨m', hm', h⟩ := forall₂_exists_of_mem_left hs m hm
      exact Or.inr ⟨m', hm', (h R hR).symm ▸ hp⟩

lemma span_singleton_pow (R : Subalgebra vk.integer K) (p : K) (n : ℕ) :
    (Submodule.span R {p} : Submodule R K) ^ n = Submodule.span R {p ^ n} := by
  induction n with
  | zero => simp [Submodule.one_eq_span]
  | succ n ih => rw [pow_succ, ih, Submodule.span_mul_span, Set.singleton_mul_singleton, pow_succ]

lemma radical_mono {R : Subalgebra vk.integer K} {I I' : Set K} (h : I ⊆ I') : radical R I ⊆ radical R I' := by
  rintro f ⟨hf, n, hn⟩
  exact ⟨hf, n, Submodule.span_mono h hn⟩

end
end Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ModelAtPoint
