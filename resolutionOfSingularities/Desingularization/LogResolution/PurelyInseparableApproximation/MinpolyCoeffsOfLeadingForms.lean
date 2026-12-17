import Desingularization.LogResolution.PurelyInseparableApproximation.MinpolyCoeffTateAlgebra
universe u
namespace Desingularization.LogResolution.DeckTransformations

theorem minpolyCoeffMemTate_of_approxByPolynomialsOfLeadingForms (hP3 : FiberSystems.ApproxByPolynomialsOfLeadingForms.{u}) : MinpolyCoeffMemTate.{u} := by
  intro H _ _ _ P Pc A m s w b hP hnorm hG hPc hb hTA hctl y hyA hy1 i
  exact TateFractionField.memTateAlgebra_one_minpoly_coeff hP3 hP hnorm hG hPc hb hTA hctl hyA hy1 i

end Desingularization.LogResolution.DeckTransformations
