import Desingularization.LogResolution.HahnFieldEmbeddings.PointClassOver
open Set IntermediateField
open scoped NNReal

namespace Desingularization.LogResolution.AdditiveWords.TransformedEmbedding
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.AbsorbingWords.HahnSeriesApproximation Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.AlgebraicClosureMatroid Desingularization.AbsorbingWords.GenericFamilyEvaluation
universe u
variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ] {N : ℕ}

theorem isometricAut_inv_apply_apply (g : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (x : Desingularization.AbsorbingWords.RealHahnSeries κ) :
    ((g⁻¹ : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) ((g : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) x) = x := by
  rw [← AlgEquiv.mul_apply, ← Subgroup.coe_mul, inv_mul_cancel]; rfl

theorem isometricAut_apply_inv_apply (g : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (x : Desingularization.AbsorbingWords.RealHahnSeries κ) :
    (g : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (((g⁻¹ : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) x) = x := by
  rw [← AlgEquiv.mul_apply, ← Subgroup.coe_mul, mul_inv_cancel]; rfl

theorem algebraicIndependent_elim_add_add_mul {L₀ : IntermediateField k κ} (hfin : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid k κ).IsRkFinite (L₀ : Set κ))
    {a' a'' cb : Fin N → κ} (hind : AlgebraicIndependent L₀ (Sum.elim a' a''))
    (hcb : ∀ i, cb i ∈ L₀) :
    AlgebraicIndependent L₀ (Sum.elim a' fun i => a' i + a'' i + cb i * a' i * a'' i) := by
  set m := fun i => a' i + a'' i + cb i * a' i * a'' i with hm
  have hu : ∀ i, 1 + cb i * a' i ≠ 0 := fun i h0 => by
    have hc : cb i ≠ 0 := fun hc => by rw [hc, zero_mul, add_zero] at h0; exact one_ne_zero h0
    have e : a' i = algebraMap L₀ κ (-(⟨cb i, hcb i⟩ : L₀)⁻¹) := by
      change a' i = -(cb i)⁻¹
      field_simp
      linear_combination h0
    exact hind.transcendental (Sum.inl i) (by simp only [Sum.elim_inl]; rw [e]; exact isAlgebraic_algebraMap _)
  have hmem : ∀ {x : κ} (B : Set κ), x ∈ L₀ → x ∈ adjoin k ((L₀ : Set κ) ∪ B) :=
    fun B hx => subset_adjoin k _ (Or.inl hx)
  have hr : ∀ {J : Type} (f : J → κ) (j : J), f j ∈ adjoin k ((L₀ : Set κ) ∪ range f) :=
    fun f j => subset_adjoin k _ (Or.inr ⟨j, rfl⟩)
  rw [← Desingularization.AbsorbingWords.isGenericOver_intermediateField_iff_algebraicIndependent] at hind ⊢
  refine Desingularization.AbsorbingWords.GenericFamilyEvaluation.isGenericOver_of_mem_adjoin hfin hind (fun j => ?_) (fun j => ?_)
  · rcases j with i | i
    · exact hr _ (Sum.inl i)
    · have h1 := hr (Sum.elim a' a'') (Sum.inl i)
      have h2 := hr (Sum.elim a' a'') (Sum.inr i)
      simp only [Sum.elim_inl, Sum.elim_inr] at h1 h2 ⊢
      exact add_mem (add_mem h1 h2) (mul_mem (mul_mem (hmem _ (hcb i)) h1) h2)
  · rcases j with i | i
    · exact hr _ (Sum.inl i)
    · have h1 := hr (Sum.elim a' m) (Sum.inl i)
      have h2 := hr (Sum.elim a' m) (Sum.inr i)
      simp only [Sum.elim_inl, Sum.elim_inr] at h1 h2 ⊢
      have e : a'' i = (m i - a' i) / (1 + cb i * a' i) := by
        rw [eq_div_iff (hu i), hm]; ring
      rw [e]
      exact div_mem (sub_mem h2 h1) (add_mem (one_mem _) (mul_mem (hmem _ (hcb i)) h1))

end Desingularization.LogResolution.AdditiveWords.TransformedEmbedding
