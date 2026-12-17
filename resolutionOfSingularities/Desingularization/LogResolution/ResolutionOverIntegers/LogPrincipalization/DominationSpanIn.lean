import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormalizedBlowupSchemeDefs
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u
namespace GermGenerators
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem dominates_refl (R : Subalgebra k K) : Dominates R R := ⟨le_rfl, subset_rfl⟩

theorem dominates_trans {R₁ R₂ R₃ : Subalgebra k K} (h₁ : Dominates R₂ R₁) (h₂ : Dominates R₃ R₂) :
    Dominates R₃ R₁ := ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

theorem spanIn_subset_spanIn_of_le {R₁ R₂ : Subalgebra k K} (h : R₁ ≤ R₂) (S : Set K) :
    spanIn R₁ S ⊆ spanIn R₂ S := by
  intro x hx
  simp only [spanIn, SetLike.mem_coe] at hx ⊢
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul r x _ hx =>
    have e : r • x = (⟨(r : K), h r.2⟩ : R₂) • x := by simp [Subalgebra.smul_def]
    rw [e]; exact Submodule.smul_mem _ _ hx

theorem spanIn_spanIn {R₁ R₂ : Subalgebra k K} (h : R₁ ≤ R₂) (S : Set K) :
    spanIn R₂ (spanIn R₁ S) = spanIn R₂ S := by
  have h1 : Submodule.span R₂ (spanIn R₁ S) = Submodule.span R₂ S := by
    refine le_antisymm ?_ (Submodule.span_mono ?_)
    · rw [Submodule.span_le]; exact spanIn_subset_spanIn_of_le h S
    · intro x hx; exact (Submodule.subset_span hx : x ∈ Submodule.span R₁ S)
  simp only [spanIn] at h1 ⊢
  rw [h1]

theorem spanIn_subset {R : Subalgebra k K} {T : Set K} (hT : T ⊆ R) : spanIn R T ⊆ R := by
  intro x hx
  simp only [spanIn, SetLike.mem_coe] at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hT hx
  | zero => exact R.zero_mem
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | smul r x _ hx => rw [Subalgebra.smul_def]; exact R.mul_mem r.2 hx

end GermGenerators
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels
