import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialSpanOfSet
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem mem_span_of_eq_sum_unitMonomial_not_mem {R : Subalgebra k K} {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ}
    {F : Set (Fin r → ℤ)} (hQR : ∀ q ∈ Q, unitMonomial e q ∈ R) {x : R} (s : Finset (Fin r → ℤ)) (h : (Fin r → ℤ) → K)
    (hsQ : ↑s ⊆ (Q : Set (Fin r → ℤ))) (hh : ∀ q ∈ s, h q ∈ R) (hsF : ∀ q ∈ s, q ∉ F)
    (hx : (x : K) = ∑ q ∈ s, unitMonomial e q * h q) :
    x ∈ Ideal.span {x : R | ∃ a ∈ Q, a ∉ F ∧ (x : K) = unitMonomial e a} := by
  have hx' : x = ∑ q ∈ s.attach, (⟨unitMonomial e q, hQR q (hsQ q.2)⟩ : R) * ⟨h q, hh q q.2⟩ := by
    apply Subtype.ext
    simp only [hx, AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul]
    exact (Finset.sum_attach s (fun q => unitMonomial e q * h q)).symm
  rw [hx']
  exact Ideal.sum_mem _ fun q _ => Ideal.mul_mem_right _ _
    (Ideal.subset_span ⟨q, hsQ q.2, hsF q q.2, rfl⟩)

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality
