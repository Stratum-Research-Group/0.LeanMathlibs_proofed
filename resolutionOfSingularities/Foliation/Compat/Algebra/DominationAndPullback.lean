import Foliation.Compat.Algebra.LogOrderTransfer
open scoped BigOperators
open MvPowerSeries
namespace Foliation.Compat.Algebra.LogOrder
open Desingularization.LogRegularModels Torification Desingularization.SemistableReduction.BirationalAlgebra Algebra
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
private theorem mem_spanIn_of_le {R S : Subalgebra k K} (h : R ≤ S) {G : Set K} {x : K}
    (hx : x ∈ spanIn R G) : x ∈ spanIn S G := by
  have hx' : x ∈ Submodule.span R G := hx
  show x ∈ Submodule.span S G
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
  | smul r y _ hy =>
    have e : (r • y : K) = (⟨(r : K), h r.2⟩ : S) • y := rfl
    rw [e]
    exact Submodule.smul_mem _ _ hy
private theorem spanIn_mono {S : Subalgebra k K} {G H : Set K} (h : G ⊆ H) :
    spanIn S G ⊆ spanIn S H :=
  fun _ hx => Submodule.span_mono h hx
theorem dominates_trans {A B C : Subalgebra k K} (h1 : Dominates A B) (h2 : Dominates B C) : Dominates A C := by
  obtain ⟨h1a, h1b⟩ := h1
  obtain ⟨h2a, h2b⟩ := h2
  exact ⟨h2a.trans h1a, h2b.trans h1b⟩
theorem eq_of_dominates_of_mem_variety (hB : SubalgebraSpectrumProperties k) {W : Model k K} (hW : IsNormalVariety W) {S R R1 : Subalgebra k K} (hS : IsLocalSubalgebra S)
    (hR : R ∈ W) (hR1 : R1 ∈ W) (h : Dominates S R) (h1 : Dominates S R1) : R = R1 := by
  obtain ⟨O, hO, hOS⟩ := hB.val_ex hS
  obtain ⟨-, hsep⟩ := hW
  exact hsep R hR R1 hR1 O hO (dominates_trans hOS h) (dominates_trans hOS h1)
theorem isNormalVariety_spec (hB : SubalgebraSpectrumProperties k) {B : Subalgebra k K} (hBc : IsAffineChart B) : IsNormalVariety (spec B) := by
  refine ⟨⟨{B}, Set.finite_singleton B, Set.singleton_nonempty B, ?_, ?_⟩, ?_⟩
  · intro A hA
    rw [Set.mem_singleton_iff] at hA
    subst hA
    exact hBc
  · exact (Set.biUnion_singleton B _).symm
  · intro R hR R' hR' O hO hOR hOR'
    have hOl := (hB.val hO).1
    have hBR : B ≤ R := ((hB.spec_iff).1 hR).2.1
    have hBO : B ≤ O := hBR.trans hOR.1
    exact (hB.centre hOl hBO).unique ⟨hR, hOR⟩ ⟨hR', hOR'⟩
theorem pullback_eq_spanIn_of_dominates {W : Model k K} (hB : SubalgebraSpectrumProperties k) (hW : IsNormalVariety W) {J : IdealSheaf k K} {R S : Subalgebra k K}
    (hS : IsLocalSubalgebra S) (hR : R ∈ W) (hSR : Dominates S R) : pullback W J S = spanIn S (J R) := by
  show spanIn S {f | ∃ R' ∈ W, Dominates S R' ∧ f ∈ J R'} = spanIn S (J R)
  congr 1
  ext f
  constructor
  · rintro ⟨R', hR', hSR', hf⟩
    rw [eq_of_dominates_of_mem_variety hB hW hS hR hR' hSR hSR']
    exact hf
  · intro hf
    exact ⟨R, hR, hSR, hf⟩
theorem pullback_subset_and_subset_spanIn_of_dominates (hB : SubalgebraSpectrumProperties k) {j : ℕ} (F : TorusInvariantPair k K j) {R S : Subalgebra k K} (hS : IsLocalSubalgebra S)
    (R1 : Subalgebra k K) (hR1 : R1 ∈ F.X) (hRR1 : Dominates R R1) (hSR : Dominates S R) :
    (∀ f ∈ pullback F.X F.π R, f ∈ pullback F.X F.π S) ∧ pullback F.X F.π S ⊆ spanIn S (pullback F.X F.π R) := by
  have hSR1 : Dominates S R1 := dominates_trans hSR hRR1
  have hpS : pullback F.X F.π S = spanIn S (F.π R1) := pullback_eq_spanIn_of_dominates hB F.var hS hR1 hSR1
  have hR1gen : F.π R1 ⊆ {f | ∃ R' ∈ F.X, Dominates R R' ∧ f ∈ F.π R'} :=
    fun f hf => ⟨R1, hR1, hRR1, hf⟩
  refine ⟨?_, ?_⟩
  · intro f hf
    have hf' : f ∈ spanIn R {f | ∃ R' ∈ F.X, Dominates R R' ∧ f ∈ F.π R'} := hf
    have hS' : f ∈ spanIn S {f | ∃ R' ∈ F.X, Dominates R R' ∧ f ∈ F.π R'} :=
      mem_spanIn_of_le hSR.1 hf'
    show f ∈ spanIn S {f | ∃ R' ∈ F.X, Dominates S R' ∧ f ∈ F.π R'}
    refine LogOrder.spanIn_mono (G := {f | ∃ R' ∈ F.X, Dominates R R' ∧ f ∈ F.π R'})
      (H := {f | ∃ R' ∈ F.X, Dominates S R' ∧ f ∈ F.π R'}) ?_ hS'
    rintro g ⟨R', h1, h2, h3⟩
    exact ⟨R', h1, dominates_trans hSR h2, h3⟩
  · rw [hpS]
    intro g hg
    have hg' : g ∈ Submodule.span S (F.π R1) := hg
    have hsub : F.π R1 ⊆ (Submodule.span R {f | ∃ R' ∈ F.X, Dominates R R' ∧ f ∈ F.π R'} : Set K) :=
      fun x hx => Submodule.subset_span (hR1gen hx)
    exact Submodule.span_mono hsub hg'
end Foliation.Compat.Algebra.LogOrder
