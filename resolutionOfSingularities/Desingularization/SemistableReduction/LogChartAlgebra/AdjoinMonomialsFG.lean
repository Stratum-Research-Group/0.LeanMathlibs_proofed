import Desingularization.SemistableReduction.LogChartAlgebra.IntegralOverEtaleInclusion
open scoped BigOperators TensorProduct
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.HomogeneousComponents
universe u

namespace HomogeneousComponents
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r c d : ℕ}

theorem adjoinMonomials_fg (A : Subalgebra k K) (e : Fin r → Kˣ) (Q' : AddSubmonoid (Fin r → ℤ)) (hA : A.FG) (hQ' : Q'.FG) :
    (adjoinMonomials A e Q').FG := by
  classical
  obtain ⟨TA, hTA⟩ := hA
  obtain ⟨G, hG, -⟩ := hQ'.exists_minimal_closure_eq
  refine ⟨TA ∪ G.image (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e), le_antisymm ?_ ?_⟩
  · refine Algebra.adjoin_le ?_
    intro x hx
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hx) with h | h
    · exact le_adjoinMonomials A e Q' (hTA ▸ Algebra.subset_adjoin h)
    · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 h
      exact laurentMonomial_mem_adjoinMonomials A e (hG ▸ AddSubmonoid.subset_closure hg)
  · refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨a, ha, rfl⟩)
    · have hle : A ≤ Algebra.adjoin k (↑(TA ∪ G.image (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e)) : Set K) := by
        rw [← hTA]; exact Algebra.adjoin_mono (by intro z hz; simp [hz])
      exact hle hx
    · rw [← hG] at ha
      induction ha using AddSubmonoid.closure_induction with
      | mem g hg => exact Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg)))
      | zero => rw [laurentMonomial_zero]; exact Subalgebra.one_mem _
      | add a b _ _ ha hb => rw [laurentMonomial_add]; exact Subalgebra.mul_mem _ ha hb

theorem exists_adjoinMonomials_le_away (A : Subalgebra k K) (e : Fin r → Kˣ) (Q Q' : AddSubmonoid (Fin r → ℤ))
    (hQ : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤) (hQ' : Q'.FG) (hmA : ∀ b ∈ Q, Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e b ∈ A) :
    ∃ b₀ ∈ Q, adjoinMonomials A e Q' ≤ away A (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e b₀) := by
  classical
  obtain ⟨G, hG, -⟩ := hQ'.exists_minimal_closure_eq
  obtain ⟨b₀, hb₀, hGb⟩ := exists_mem_forall_add_mem_of_closure_eq_top hQ G
  refine ⟨b₀, hb₀, Algebra.adjoin_le ?_⟩
  have hinv : (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e b₀)⁻¹ ∈ away A (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e b₀) := Algebra.subset_adjoin (Or.inr rfl)
  rintro x (hx | ⟨a, ha, rfl⟩)
  · exact Algebra.subset_adjoin (Or.inl hx)
  · rw [← hG] at ha
    induction ha using AddSubmonoid.closure_induction with
    | mem g hg =>
      have h1 : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e g = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e (g + b₀) * (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e b₀)⁻¹ := by
        rw [laurentMonomial_add, mul_assoc, mul_inv_cancel₀ (laurentMonomial_ne_zero e b₀), mul_one]
      rw [h1]
      exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl (hmA _ (hGb g hg)))) hinv
    | zero => rw [laurentMonomial_zero]; exact Subalgebra.one_mem _
    | add a b _ _ ha hb => rw [laurentMonomial_add]; exact Subalgebra.mul_mem _ ha hb

theorem laurentMonomial_inv (e : Fin r → Kˣ) (b : Fin r → ℤ) : (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e b)⁻¹ = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e (-b) :=
  (eq_inv_of_mul_eq_one_left (laurentMonomial_neg_mul e b)).symm
end HomogeneousComponents
end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
