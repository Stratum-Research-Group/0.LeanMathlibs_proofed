import Desingularization.Ultralimits.CoeffVanishingIdeal
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.PolynomialFamilyDefs
universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.PthRootDecomposition

noncomputable def jacobianFirstBlock {E : Type u} [NormedField E] {n m' : ℕ}
    (T : E →+* MvPowerSeries (Fin n ⊕ Fin m') E) (t : Fin n → E) :
    Matrix (Fin n) (Fin n) E :=
  Matrix.of fun i l => MvPowerSeries.coeff (Finsupp.single (Sum.inl l) 1) (T (t i))

end Desingularization.SemistableReduction.UniversalPolydiscs.PthRootDecomposition
