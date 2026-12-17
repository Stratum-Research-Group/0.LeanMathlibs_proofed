import Desingularization.SemistableReduction.FiniteResidueOrbits.FlagResiduesAlgebraic
universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials

theorem finiteOrbitsOnResidueClasses_of_existsFrameOverEtaleExtension {p : ℕ} [Fact p.Prime] (h3 : Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames.ExistsFrameOverEtaleExtension.{u} p) (hFiniteOrbitsOfWoundStab : FiniteOrbitsOfWoundStabilizer.{u} p)
    (hWoundInvariance : IsWoundInvariance.{u} p) (hPB : OrthonormalPBasisTransfer.{u} p) (hB : Desingularization.SemistableReduction.AlgClosedValuedFields.ExistsBestApproximation.{u}) : FiniteOrbitsOnResidueClasses.{u} p :=
  OrthonormalFlagResidues.finiteOrbitsOnResidueClasses_of_flagResiduesAlgebraic h3 hFiniteOrbitsOfWoundStab hWoundInvariance hPB hB OrthonormalFlagResidues.flagResiduesAlgebraicOverAdjoinResidues

end Desingularization.SemistableReduction.AdditivePolynomials
