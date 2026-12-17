import Desingularization.LogResolution.LogChartAlgebra.IntegralOverEtale
open scoped BigOperators TensorProduct
namespace Desingularization.LogResolution.BirationalAlgebra.LogCharts
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.BirationalAlgebra.LogCharts.SaturatedMonomials
universe u

namespace SaturatedMonomials
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r c d : ℕ}

theorem adjoinMonomials_fg (A : Subalgebra k K) (e : Fin r → Kˣ) (Q' : AddSubmonoid (Fin r → ℤ)) (hA : A.FG) (hQ' : Q'.FG) :
    (adjoinMonomials A e Q').FG := by
  classical
  obtain ⟨TA, hTA⟩ := hA
  obtain ⟨G, hG, -⟩ := hQ'.exists_minimal_closure_eq
  refine ⟨TA ∪ G.image (laurentMonomial e), le_antisymm ?_ ?_⟩
  · refine Algebra.adjoin_le ?_
    intro x hx
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hx) with h | h
    · exact le_adjoinMonomials A e Q' (hTA ▸ Algebra.subset_adjoin h)
    · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 h
      exact laurentMonomial_mem_adjoinMonomials A e (hG ▸ AddSubmonoid.subset_closure hg)
  · refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨a, ha, rfl⟩)
    · have hle : A ≤ Algebra.adjoin k (↑(TA ∪ G.image (laurentMonomial e)) : Set K) := by
        rw [← hTA]; exact Algebra.adjoin_mono (by intro z hz; simp [hz])
      exact hle hx
    · rw [← hG] at ha
      induction ha using AddSubmonoid.closure_induction with
      | mem g hg => exact Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg)))
      | zero => rw [laurentMonomial_zero]; exact Subalgebra.one_mem _
      | add a b _ _ ha hb => rw [laurentMonomial_add]; exact Subalgebra.mul_mem _ ha hb

end SaturatedMonomials
end Desingularization.LogResolution.BirationalAlgebra.LogCharts
