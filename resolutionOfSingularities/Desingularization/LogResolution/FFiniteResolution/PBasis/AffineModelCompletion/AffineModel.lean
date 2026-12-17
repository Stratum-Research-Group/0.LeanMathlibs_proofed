import Desingularization.LogResolution.LocalMonomialization.ValuationCharts
import Desingularization.LogResolution.ValuationCharts.CenterSubalgebra
open scoped NNReal

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

universe u

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

def IsAffineModel (w : Valuation Ω ℝ≥0) (K : IntermediateField k Ω) (A : Subalgebra k Ω) : Prop :=
  A.FG ∧ (∀ f ∈ A, w f ≤ 1) ∧ ∀ f, f ∈ K ↔ ∃ g ∈ A, ∃ h ∈ A, f = g / h

theorem IsAffineModel.le_toSubalgebra {w : Valuation Ω ℝ≥0} {K : IntermediateField k Ω} {A : Subalgebra k Ω} (h : IsAffineModel w K A) :
    A ≤ K.toSubalgebra :=
  fun f hf => (h.2.2 f).2 ⟨f, hf, 1, one_mem _, by simp⟩

open IntermediateField Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalMonomialization.AdjoinFractions in
theorem exists_isAffineModel {w : Valuation Ω ℝ≥0} (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1)
    (K : IntermediateField k Ω) (hK : Algebra.EssFiniteType k K) (s : Finset Ω) (hs : ∀ z ∈ s, z ∈ K ∧ w z ≤ 1) :
    ∃ A, IsAffineModel w K A ∧ ∀ z ∈ s, z ∈ A := by
  classical
  obtain ⟨t, ht⟩ := IntermediateField.essFiniteType_iff.1 hK
  let g' : Ω → Ω := fun z => if w z ≤ 1 then z else z⁻¹
  have hg' : ∀ z, w (g' z) ≤ 1 := by
    intro z; by_cases hz : w z ≤ 1
    · simp only [g', if_pos hz]; exact hz
    · simp only [g', if_neg hz, map_inv₀]; exact inv_le_one_of_one_le₀ (le_of_lt (not_le.mp hz))
  refine ⟨Algebra.adjoin k ((t.image g' ∪ s : Finset Ω) : Set Ω),
    ⟨Subalgebra.fg_adjoin_finset _, valuation_le_one_of_mem_adjoin hw ?_, forall_mem_iff_exists_div_iff_adjoin_eq.2 ?_⟩,
    fun z hz => Algebra.subset_adjoin (by simp [hz])⟩
  · intro z hz
    simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image, Finset.mem_coe] at hz
    rcases hz with ⟨y, _, rfl⟩ | hz
    · exact hg' y
    · exact (hs z hz).2
  rw [intermediateField_adjoin_algebra_adjoin]
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    intro z hz
    simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image, Finset.mem_coe] at hz
    rcases hz with ⟨y, hy, rfl⟩ | hz
    · have hyK : y ∈ K := ht ▸ IntermediateField.subset_adjoin k _ hy
      show g' y ∈ K
      by_cases hy1 : w y ≤ 1
      · simp only [g', if_pos hy1]; exact hyK
      · simp only [g', if_neg hy1]; exact K.inv_mem hyK
    · exact (hs z hz).1
  · rw [← ht, IntermediateField.adjoin_le_iff]
    intro y hy
    have hmem : g' y ∈ IntermediateField.adjoin k ((t.image g' ∪ s : Finset Ω) : Set Ω) :=
      IntermediateField.subset_adjoin k _ (by simp only [Finset.coe_union, Finset.coe_image,
        Set.mem_union, Set.mem_image, Finset.mem_coe]; exact Or.inl ⟨y, hy, rfl⟩)
    by_cases hy1 : w y ≤ 1
    · simp only [g', if_pos hy1] at hmem; exact hmem
    · simp only [g', if_neg hy1] at hmem; simpa using inv_mem hmem

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion
