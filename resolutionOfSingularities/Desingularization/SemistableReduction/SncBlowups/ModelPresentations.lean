import Desingularization.SemistableReduction.PolydiscInvariance.CubeDecompositionDefs
import Desingularization.SemistableReduction.GlobalPresentations.StableRefinement
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.SingularLocusIdeals.ModelDomination
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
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
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma isOpenSubspace_self (hV : NormalVarietyProperties k) {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) : Desingularization.LogRegularModels.IsOpenSubspace X X :=
  ⟨subset_rfl, fun _ hR => hV.pt hX hR⟩

lemma isLocalSubalgebra_of_mem (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) {X : Desingularization.LogRegularModels.Model k K} (hX : Desingularization.LogRegularModels.IsNormalVariety X) {R : Subalgebra k K} (hR : R ∈ X) :
    BirationalAlgebra.IsLocalSubalgebra R := by
  obtain ⟨A, -, hRA, -⟩ := hV.pt hX hR
  exact (hB.spec_iff.1 hRA).1

lemma dominates_refl (R : Subalgebra k K) : Desingularization.LogRegularModels.Dominates R R := ⟨le_rfl, subset_rfl⟩

lemma isMember_iff_of_samePresentations {j : ℕ} {F F' : Desingularization.LogRegularModels.TorusInvariantPair k K j} {V V' : Desingularization.LogRegularModels.Model k K} {c : PresentationChain F V} {c' : PresentationChain F' V'}
    (ht : c'.tor = c.tor) (hs : SamePresentations c c') {R : Subalgebra k K} (hR : R ∈ V') {p : LocalPresentation k K} :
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

lemma span_singleton_pow (R : Subalgebra k K) (p : K) (n : ℕ) :
    (Submodule.span R {p} : Submodule R K) ^ n = Submodule.span R {p ^ n} := by
  induction n with
  | zero => simp [Submodule.one_eq_span]
  | succ n ih => rw [pow_succ, ih, Submodule.span_mul_span, Set.singleton_mul_singleton, pow_succ]

lemma radical_mono {R : Subalgebra k K} {I I' : Set K} (h : I ⊆ I') : Desingularization.LogRegularModels.radical R I ⊆ Desingularization.LogRegularModels.radical R I' := by
  rintro f ⟨hf, n, hn⟩
  exact ⟨hf, n, Submodule.span_mono h hn⟩

end
end Desingularization.SemistableReduction.SingularLocusIdeals.ModelDomination
