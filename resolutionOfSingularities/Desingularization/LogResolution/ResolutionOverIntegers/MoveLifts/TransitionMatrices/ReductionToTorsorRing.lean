import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.UniversalShiftRing
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions

namespace UniversalReductionRing

universe w

abbrev modP (p : ℕ) (S : Type w) [CommRing S] : Type w := S ⧸ Ideal.span {(p : S)}

abbrev PolyVars (n r' nB : ℕ) : Type := (Fin n ⊕ Fin r') ⊕ (Fin nB ⊕ Fin nB)

abbrev modPPolyRing (p n r' nB : ℕ) (S : Type w) [CommRing S] : Type w := MvPolynomial (PolyVars n r' nB) (modP p S)

end UniversalReductionRing

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
