import Desingularization.FunctorialResolution.LaurentCharts.ArcsToLaurentData
import Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGenerators.HomogeneousGenerators
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.WeightedCentrePolynomials
namespace Desingularization.FunctorialResolution.LaurentCharts.WeightedMonomialSpans
universe u

section

open MvPolynomial

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.span_homogeneous_weightedMonomialSubmodule {A : Type u} [CommRing A] [IsDomain A] {r : ℕ} (𝔠 𝔞 : Ideal A) (𝔡 : Fin r → Ideal A) (d : ℕ) :
    Submodule.span A {x | x ∈ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule 𝔠 𝔞 𝔡 d ∧ _root_.Desingularization.FunctorialResolution.LaurentCharts.IsHomogeneousFraction x} = _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule 𝔠 𝔞 𝔡 d := by
  classical
  apply le_antisymm
  · exact Submodule.span_le.2 fun x hx => hx.1
  · intro x hx
    rw [← _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.map_weightedCenterPolynomial] at hx
    obtain ⟨g, hg, rfl⟩ := Submodule.mem_map.1 hx
    rw [g.as_sum, map_sum]
    refine Submodule.sum_mem _ fun a ha => Submodule.subset_span ⟨?_, ?_⟩
    · rw [← _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.map_weightedCenterPolynomial]
      exact Submodule.mem_map_of_mem (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.HomogeneousSubmodules.isMonomialClosed_weightedCenterPolynomial 𝔠 𝔞 𝔡 d g hg a)
    · exact _root_.Desingularization.FunctorialResolution.LaurentCharts.HomogeneousGenerators.isHomogeneous_monomial a _ (mem_support_iff.1 ha)

end

end Desingularization.FunctorialResolution.LaurentCharts.WeightedMonomialSpans
