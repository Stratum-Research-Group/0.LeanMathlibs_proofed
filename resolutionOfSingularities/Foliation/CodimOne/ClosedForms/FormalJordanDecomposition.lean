import Foliation.CodimOne.ClosedForms.TorusAndWeightStatements
import Foliation.CodimOne.ClosedForms.DerivationJordanDecomposition
import Foliation.CodimOne.ClosedForms.AdjointJordanDecomposition
import Foliation.CodimOne.ClosedForms.CommonEigencoordinates
import Foliation.CodimOne.ClosedForms.NilpotentLinearPart

universe u v w

namespace Foliation.CodimOne.ClosedForms

theorem derivation_jordanDecomposition : AdicJordanDecompositionOfDerivation.{u, v, w} := by
  intro K _ _ _ σ _ _ X₀ hX
  obtain ⟨ha, hb⟩ := exists_unique_isAdicJordanDecomposition_and_mem_of_isAdicClosed K σ X₀ hX
  exact ⟨ha, fun S N hJ => ⟨hb S N hJ, isAdicJordanDecomposition_lie_jordanDecomposition K σ X₀ hX S N hJ⟩,
    fun ι _ S B hS hc => exists_eigencoordinates_of_commute_isAdicSemisimple K σ ι S B hS hc, isNilpotent_induced_of_isNilpotent_linearPartMatrix K σ X₀ hX⟩

end Foliation.CodimOne.ClosedForms
