import Foliation.Curves.GlobalStep.DerivationOrderLowerBound
import Foliation.Curves.GlobalStep.LocalAlgebraStatements

namespace Foliation.Curves.GlobalStep

theorem derivationOrderEqMinCoefficientValuation : DerivationOrderEqMinCoefficientValuation := by
  intro k K _ _ _ _ hfg n b hb μ htriv s hs y hy θ hθ
  let D : DivisorialValuationCoordinates k K := ⟨n, μ, htriv, s, hs, y, hy⟩
  have : FiniteDimensional D.coordinateField K := D.finiteDimensional_over_coordinateField hfg b hb
  exact D.exists_orderOfDerivationEq_of_derivation_ne_zero θ hθ

end Foliation.Curves.GlobalStep
