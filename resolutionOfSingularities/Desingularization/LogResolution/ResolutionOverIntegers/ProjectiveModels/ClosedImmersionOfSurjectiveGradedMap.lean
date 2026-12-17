import Mathlib
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveBlowup

open AlgebraicGeometry

theorem iSup_basicOpen_pos_degree_eq_top {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] :
    ⨆ (k : Σ i : ℕ+, 𝒜 i), Proj.basicOpen 𝒜 (k.2 : A) = ⊤ := by
  classical
  refine Proj.iSup_basicOpen_eq_top 𝒜 (fun k : (Σ i : ℕ+, 𝒜 i) => (k.2 : A)) ?_
  intro a ha
  have h0 : GradedRing.proj 𝒜 0 a = 0 := (HomogeneousIdeal.mem_irrelevant_iff 𝒜 a).1 ha
  rw [← DirectSum.sum_support_decompose 𝒜 a]
  refine Ideal.sum_mem _ (fun i _ => ?_)
  rcases Nat.eq_zero_or_pos i with h | h
  · subst h
    have : ((DirectSum.decompose 𝒜 a 0 : 𝒜 0) : A) = 0 := h0
    rw [this]
    exact Ideal.zero_mem _
  · exact Ideal.subset_span ⟨⟨⟨i, h⟩, DirectSum.decompose 𝒜 a i⟩, rfl⟩

end Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.ProjectiveBlowup
