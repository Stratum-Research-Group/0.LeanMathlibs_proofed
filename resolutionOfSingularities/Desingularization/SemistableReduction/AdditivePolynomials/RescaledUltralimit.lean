import Desingularization.SemistableReduction.ImmediateRadicialExtensions.TriangularPBasisFrames
import Desingularization.OrthogonalPBasis.AsymptoticConeField
universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials

theorem existsRescaledUltralimit : Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames.ExistsRescaledUltralimit.{u} := by
  intro H _ _ t U ht
  exact ⟨Desingularization.PowerSeriesHomomorphisms.AsymptoticCone.AsymptoticConeField H t U ht, inferInstance, inferInstance, Desingularization.PowerSeriesHomomorphisms.AsymptoticCone.exponentiallyBoundedSubring t ht, Desingularization.PowerSeriesHomomorphisms.AsymptoticCone.toAsymptoticConeField H t U ht,
    Desingularization.PowerSeriesHomomorphisms.AsymptoticCone.toAsymptoticConeField_surjective H t U ht, fun x => Iff.rfl, fun x => Desingularization.PowerSeriesHomomorphisms.AsymptoticCone.tendsto_norm_rpow_toAsymptoticConeField t U ht x⟩

end Desingularization.SemistableReduction.AdditivePolynomials
