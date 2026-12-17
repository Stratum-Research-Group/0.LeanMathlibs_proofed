import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.ExtendedLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.AdjoinedLocalizationCoaction
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.LiftToChartRingKernel
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.ChartLocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.DominationComapBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension
open MvPolynomial Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LaurentChartExtendedIdeal
universe u

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Field K'] [Algebra Λ K] [Algebra K K'] [Algebra Λ K']
  [IsScalarTower Λ K K']

theorem fg_awayMixedLaurentExtension (A : Subalgebra Λ K) (hA : A.FG) (h : K) {e₁ e₂ : ℕ} (z : Fin (e₁ + e₂) → K') :
    (awayMixedLaurentExtension A h z).FG := by
  have h1 : (adjoinInverse A h).FG := by
    rw [adjoinInverse, Algebra.adjoin_union, Algebra.adjoin_eq]
    exact hA.sup (Subalgebra.fg_def.2 ⟨_, Set.finite_singleton _, rfl⟩)
  have h2 : (mapToExtensionField (K' := K') (adjoinInverse A h)).FG := h1.map _
  rw [awayMixedLaurentExtension, Algebra.adjoin_union, Algebra.adjoin_union, Algebra.adjoin_eq]
  refine (h2.sup (Subalgebra.fg_def.2 ⟨_, Set.finite_range z, rfl⟩)).sup
    (Subalgebra.fg_def.2 ⟨_, ?_, rfl⟩)
  exact (Set.finite_range (fun i : Fin e₁ => (z (Fin.castAdd e₂ i))⁻¹)).subset
    (by rintro x ⟨i, rfl⟩; exact ⟨i, rfl⟩)

end
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension
