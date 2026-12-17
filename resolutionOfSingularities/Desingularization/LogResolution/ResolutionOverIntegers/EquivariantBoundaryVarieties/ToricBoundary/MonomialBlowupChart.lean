import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricChartLayerLogCoordinates
import Desingularization.CommutativeAlgebra.Saturation
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogRegularLocus Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation
universe u

theorem fg_closure_union_of_finite {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} (hQ : Q.FG) {T : Set (Fin r → ℤ)} (hT : T.Finite) :
    (AddSubmonoid.closure ((Q : Set (Fin r → ℤ)) ∪ T)).FG := by
  classical
  obtain ⟨G, hG, -⟩ := hQ.exists_minimal_closure_eq
  refine (AddSubmonoid.fg_iff _).2 ⟨↑(G ∪ hT.toFinset), ?_, (G ∪ hT.toFinset).finite_toSet⟩
  rw [Finset.coe_union, Set.Finite.coe_toFinset, AddSubmonoid.closure_union, hG, AddSubmonoid.closure_union,
    AddSubmonoid.closure_eq]

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem adjoin_union_div_unitMonomial_eq {A : Subalgebra k K} {r : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)}
    (hmem : ∀ a ∈ Q, unitMonomial e a ∈ A) (Γ : Set (Fin r → ℤ)) (j : Fin r → ℤ) :
    Algebra.adjoin k ((A : Set K) ∪ (fun f => f / unitMonomial e j) '' (unitMonomial e '' Γ)) =
      Algebra.adjoin k ((A : Set K) ∪ {f | ∃ q ∈ AddSubmonoid.closure ((Q : Set (Fin r → ℤ)) ∪
        (fun g => g - j) '' Γ), f = unitMonomial e q}) := by
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl hx)
    · refine Algebra.subset_adjoin (Or.inr ⟨γ - j, AddSubmonoid.subset_closure (Or.inr ⟨γ, hγ, rfl⟩), ?_⟩)
      exact (unitMonomial_sub e γ j).symm
  · rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨q, hq, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl hx)
    · induction hq using AddSubmonoid.closure_induction with
      | mem x hx =>
        rcases hx with hx | ⟨γ, hγ, rfl⟩
        · exact Algebra.subset_adjoin (Or.inl (hmem x hx))
        · refine Algebra.subset_adjoin (Or.inr ⟨_, ⟨γ, hγ, rfl⟩, ?_⟩)
          exact (unitMonomial_sub e γ j).symm
      | zero => rw [unitMonomial_zero]; exact Subalgebra.one_mem _
      | add x y _ _ hx hy => rw [unitMonomial_add]; exact Subalgebra.mul_mem _ hx hy
end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood
