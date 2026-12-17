import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.MulSpanSet
namespace Desingularization.SemistableReduction.BallFamilies.WallQuotient
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
open scoped Pointwise
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma mul_mem_spanIn_pow_mul {R R₀ : Subalgebra k K} (hle : R ≤ R₀) {P B : Set K} {n : ℕ} {p q : K}
    (hp : p ∈ (Submodule.span R₀ (Desingularization.LogRegularModels.spanIn R₀ P) ^ n : Submodule R₀ K)) (hq : q ∈ Desingularization.LogRegularModels.spanIn R₀ B) :
    p * q ∈ Desingularization.LogRegularModels.spanIn R₀ (Desingularization.LogRegularModels.spanIn R {x | ∃ a ∈ ((Submodule.span R P ^ n : Submodule R K) : Set K),
      ∃ b ∈ B, x = a * b}) := by
  unfold Desingularization.LogRegularModels.spanIn at hp
  rw [Submodule.span_eq, Submodule.span_pow] at hp
  have h1 : p * q ∈ Submodule.span R₀ (P ^ n) * Submodule.span R₀ B :=
    Submodule.mul_mem_mul hp hq
  rw [Submodule.span_mul_span] at h1
  refine spanIn_subset_of_subset_spanIn (T := P ^ n * B) ?_ h1
  rintro x ⟨y, hy, z, hz, rfl⟩
  refine subset_spanIn (subset_spanIn ⟨y, ?_, z, hz, rfl⟩)
  rw [SetLike.mem_coe, Submodule.span_pow]
  exact Submodule.subset_span hy

end

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

lemma exists_mem_space_dominated_of_mem_blowup {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N : ℕ} (hc : IsOneVariableCube A B i μ N)
    {Ξ : Desingularization.LogRegularModels.IdealSheaf k B.K} {R' : Subalgebra k B.K} (hR' : R' ∈ Desingularization.LogRegularModels.normalizedBlowup B.space Ξ) :
    ∃ R ∈ A.space, Desingularization.LogRegularModels.Dominates R' (R.map i) ∧ μ ∈ R' ∧ (∀ p ∈ powIdeal A.F.π N R, i p / μ ∈ R') ∧
      ∃ C, R' ∈ Desingularization.LogRegularModels.spec C := by
  obtain ⟨R1, hR1, j, _, _, C, _, hR'C, hd⟩ := hR'
  have h1 : R1 ∈ B.F.X := hR1
  rw [hc.X_eq] at h1
  obtain ⟨R, hR, hd1, hs⟩ := h1
  refine ⟨R, hR, dominates_trans hd hd1, hd.1 (mem_of_mem_spec_normalize_adjoin hs (Or.inl (Or.inr ⟨(), rfl⟩))),
    fun p hp => hd.1 (mem_of_mem_spec_normalize_adjoin hs (Or.inr (Set.mem_iUnion.mpr ⟨(), p, hp, rfl⟩))),
    C, hR'C⟩

end Desingularization.SemistableReduction.BallFamilies.WallQuotient
