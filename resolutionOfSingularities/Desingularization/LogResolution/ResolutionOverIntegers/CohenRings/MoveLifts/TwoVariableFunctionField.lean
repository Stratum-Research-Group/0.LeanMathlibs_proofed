import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedTaylorPresentation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PolynomialPBasisPair
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PBasis
open MvPowerSeries Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedReparametrization.TwoVariableExample

variable (k : Type u) [Field k]

abbrev PolynomialTwoVars := MvPolynomial (Fin 2) k
abbrev FunctionFieldTwoVars := FractionRing (PolynomialTwoVars k)

noncomputable def polynomialToFunctionField : PolynomialTwoVars k →ₐ[k] FunctionFieldTwoVars k := IsScalarTower.toAlgHom k (PolynomialTwoVars k) (FunctionFieldTwoVars k)

theorem polynomialToFunctionField_apply (P : PolynomialTwoVars k) : polynomialToFunctionField k P = algebraMap (PolynomialTwoVars k) (FunctionFieldTwoVars k) P := rfl

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedReparametrization.TwoVariableExample
