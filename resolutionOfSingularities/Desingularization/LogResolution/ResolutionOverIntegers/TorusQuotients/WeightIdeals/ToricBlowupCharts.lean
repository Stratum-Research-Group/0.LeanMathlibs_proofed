import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.BasicOpenRestriction
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CubeBlowupPolynomialChart
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

noncomputable def blowupChartMonomials {l : ℕ} (v : Fin l → K') (Γ : Finset K') (s : K') : Finset K' := by
  classical exact Finset.univ.image v ∪ Γ.image (fun γ => γ / s)

theorem normalizedBlowupChart_polynomialChart_eq_toricChart (A : Subalgebra k K) {l : ℕ} (v : Fin l → K') (Γ : Finset K') (s : K') :
    normalizedBlowupChart (polynomialChart A v) (Γ : Set K') s = toricChart A (blowupChartMonomials v Γ s : Set K') := by
  classical
  unfold normalizedBlowupChart toricChart
  congr 1
  have hE : (blowupChartMonomials v Γ s : Set K') = Set.range v ∪ (fun γ => γ / s) '' (Γ : Set K') := by
    simp [blowupChartMonomials, Finset.coe_union, Finset.coe_image, Set.image_univ]
  rw [hE]
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro x (hx | hx)
    · revert x
      show polynomialChart A v ≤ _
      apply Algebra.adjoin_le
      rintro x (hx | hx)
      · exact Algebra.subset_adjoin (Or.inl hx)
      · exact Algebra.subset_adjoin (Or.inr (Or.inl hx))
    · exact Algebra.subset_adjoin (Or.inr (Or.inr hx))
  · apply Algebra.adjoin_le
    rintro x (hx | hx | hx)
    · exact Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inl hx)))
    · exact Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inr hx)))
    · exact Algebra.subset_adjoin (Or.inr hx)

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PolynomialChartAtPrime
