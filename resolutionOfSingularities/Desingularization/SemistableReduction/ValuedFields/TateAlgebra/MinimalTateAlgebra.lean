import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.TateAlgebraCoeff
universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

theorem tateAlgebra_isMinimal (hP3 : HullDynamics.cubicPolynomial.{u}) : MinimalTateGenerators.{u} := by
  intro H _ _ _ P Pc A m s w b hP hnorm hG hPc hb hTA hctl y hyA hy1 i
  exact MinimalTateAlgebra.coeff_mem_tateAlgebra hP3 hP hnorm hG hPc hb hTA hctl hyA hy1 i

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
