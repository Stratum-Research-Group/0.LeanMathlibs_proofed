import Desingularization.SemistableReduction.WeightedGaussCompletion.FiniteOrbitOfWound
universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames

theorem finiteOrbitsOfWoundStabilizer_of_unitriangularNormLeOne {p : ℕ} [Fact p.Prime] (hUnitriangularNormLeOne : UnitriangularNormLeOneOfWound.{u} p) (hA : Desingularization.NonarchimedeanAnalysis.ExistsIsometricCompleteAlgClosed.{u}) : FiniteOrbitsOfWoundStabilizer.{u} p := by
  intro κ L _ _ _ _ _ k₁ N m j u w x J Γ hu hJ hW hwi hxi hxw halg hΓ i
  exact UltraproductGenericPoint.finite_orbit_of_isWound hUnitriangularNormLeOne hA κ L k₁ N m j u w x J Γ hu hJ hW hwi hxi hxw halg hΓ i

end Desingularization.SemistableReduction.AdditivePolynomials
