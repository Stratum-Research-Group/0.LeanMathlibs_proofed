import Desingularization.SemistableReduction.PolydiscInvariance.CubeCellDecomposition
open scoped BigOperators

namespace Desingularization.SemistableReduction.CubeTranslations.MonomialIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem dominates_trans {a b c : Subalgebra k K} (h₁ : Desingularization.LogRegularModels.Dominates a b) (h₂ : Desingularization.LogRegularModels.Dominates b c) : Desingularization.LogRegularModels.Dominates a c :=
  ⟨h₂.1.trans h₁.1, h₂.2.trans h₁.2⟩

theorem spanIn_subset_of_le {R₁ R₂ : Subalgebra k K} (h : R₁ ≤ R₂) (S : Set K) :
    Desingularization.LogRegularModels.spanIn R₁ S ⊆ Desingularization.LogRegularModels.spanIn R₂ S := by
  intro x hx
  simp only [Desingularization.LogRegularModels.spanIn, SetLike.mem_coe] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul r x _ hx =>
    have e : r • x = (⟨(r : K), h r.2⟩ : R₂) • x := by simp [Subalgebra.smul_def]
    rw [e]; exact Submodule.smul_mem _ _ hx

theorem span_spanIn_of_le {R O : Subalgebra k K} (h : R ≤ O) (X : Set K) :
    Submodule.span O (Desingularization.LogRegularModels.spanIn R X) = Submodule.span O X := by
  refine le_antisymm ?_ (Submodule.span_mono ?_)
  · rw [Submodule.span_le]; exact spanIn_subset_of_le h X
  · intro x hx; exact (Submodule.subset_span hx : x ∈ Submodule.span R X)

theorem span_setOfMul_eq_mul_span (O : Subalgebra k K) (X Y : Set K) :
    Submodule.span O {f | ∃ a ∈ X, ∃ b ∈ Y, f = a * b} = Submodule.span O X * Submodule.span O Y := by
  rw [Submodule.span_mul_span]
  congr 1
  ext f
  simp only [Set.mem_ofPred_eq, Set.mem_mul]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩

theorem mem_spanIn_singleton {R : Subalgebra k K} {f g : K} : f ∈ Desingularization.LogRegularModels.spanIn R {g} ↔ ∃ a ∈ R, f = a * g := by
  simp only [Desingularization.LogRegularModels.spanIn, SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨a, a.2, by simp [Subalgebra.smul_def]⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a, ha⟩, by simp [Subalgebra.smul_def]⟩

theorem mulIdeal_principalIdeal (a b : K) : mulIdeal (Desingularization.SemistableReduction.Cubes.principalIdeal (k := k) a) (Desingularization.SemistableReduction.Cubes.principalIdeal b) = Desingularization.SemistableReduction.Cubes.principalIdeal (a * b) := by
  funext R
  simp only [mulIdeal, Desingularization.SemistableReduction.Cubes.principalIdeal]
  apply le_antisymm
  · show Desingularization.LogRegularModels.spanIn R _ ⊆ Desingularization.LogRegularModels.spanIn R _
    simp only [Desingularization.LogRegularModels.spanIn]
    intro x hx
    rw [SetLike.mem_coe] at hx ⊢
    refine (Submodule.span_le.2 ?_) hx
    rintro f ⟨a', ha', b', hb', rfl⟩
    obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton.1 ha'
    obtain ⟨s, hs, rfl⟩ := mem_spanIn_singleton.1 hb'
    have : r * a * (s * b) = (r * s) * (a * b) := by ring
    rw [SetLike.mem_coe, this]
    exact (mem_spanIn_singleton (R := R)).2 ⟨r * s, R.mul_mem hr hs, rfl⟩
  · show Desingularization.LogRegularModels.spanIn R _ ⊆ Desingularization.LogRegularModels.spanIn R _
    simp only [Desingularization.LogRegularModels.spanIn]
    intro x hx
    rw [SetLike.mem_coe] at hx ⊢
    refine (Submodule.span_le.2 ?_) hx
    rintro f hf
    rw [Set.mem_singleton_iff] at hf
    subst hf
    exact Submodule.subset_span ⟨a, Submodule.subset_span rfl, b, Submodule.subset_span rfl, rfl⟩

theorem principalIdeal_one : Desingularization.SemistableReduction.Cubes.principalIdeal (k := k) (1 : K) = fun R : Subalgebra k K => (R : Set K) := by
  funext R
  ext x
  simp only [Desingularization.SemistableReduction.Cubes.principalIdeal]
  rw [mem_spanIn_singleton]
  constructor
  · rintro ⟨a, ha, rfl⟩; simpa using ha
  · intro hx; exact ⟨x, hx, by ring⟩
end
end Desingularization.SemistableReduction.CubeTranslations.MonomialIdeals
