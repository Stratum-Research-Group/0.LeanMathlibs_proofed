import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.LocalHypothesesAndConclusions
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PresentationChains.CodimensionBoundsAndStableIdeals
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ModelsAtPoints
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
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

lemma isOpenIn_self (hV : VarietyProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) : IsOpenIn X X :=
  ⟨subset_rfl, fun _ hR => hV.pt hX hR⟩

lemma isLocalSubalgebra_of_mem (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {R : Subalgebra k K} (hR : R ∈ X) :
    BirationalSubalgebras.IsLocalSubalgebra R := by
  obtain ⟨A, -, hRA, -⟩ := hV.pt hX hR
  exact (hB.spec_iff.1 hRA).1

lemma dominates_refl (R : Subalgebra k K) : Dominates R R := ⟨le_rfl, subset_rfl⟩

lemma isMember_iff_of_sameFamiliesAt {j : ℕ} {F F' : TorusVarietyWithBoundary k K j} {V V' : BirationalSpace k K} {c : PresentationChain F V} {c' : PresentationChain F' V'}
    (ht : c'.tor = c.tor) (hs : SameFamiliesAt c c') {R : Subalgebra k K} (hR : R ∈ V') {p : LocalPresentation k K} :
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

lemma radicalIn_mono {R : Subalgebra k K} {I I' : Set K} (h : I ⊆ I') : radicalIn R I ⊆ radicalIn R I' := by
  rintro f ⟨hf, n, hn⟩
  exact ⟨hf, n, Submodule.span_mono h hn⟩

end
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ModelsAtPoints
