import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.FieldFormallySmooth
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace ToricChartCriterion
open IsLocalRing

universe u

theorem cotangentSpaceToKaehlerInjective (p : ℕ) [Fact p.Prime] : CotangentSpaceToKaehlerInjective.{u} p := by
  intro A _ _ _ _ x hx h0
  have hinj := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.kerCotangentToTensorInjective.{u} p A
  have hker : RingHom.ker (algebraMap A (ResidueField A)) = maximalIdeal A := ker_residue
  have hx' : x ∈ RingHom.ker (algebraMap A (ResidueField A)) := hker ▸ hx
  have h1 : KaehlerDifferential.kerCotangentToTensor (ZMod p) A (ResidueField A)
      ((RingHom.ker (algebraMap A (ResidueField A))).toCotangent ⟨x, hx'⟩) =
      KaehlerDifferential.kerCotangentToTensor (ZMod p) A (ResidueField A) 0 := by
    rw [map_zero, KaehlerDifferential.kerCotangentToTensor_toCotangent]
    exact h0
  have h2 := hinj h1
  rw [Ideal.toCotangent_eq_zero] at h2
  rw [← hker]
  exact h2

end ToricChartCriterion
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
