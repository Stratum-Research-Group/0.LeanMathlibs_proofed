import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.FlatnessAndRelativePerfection
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.FieldFormallySmooth
open IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity

theorem cotangentSpaceToKaehler_injective (p : ℕ) [Fact p.Prime] : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.CotangentSpaceToKaehlerInjective.{u} p := by
  intro A _ _ _ _ x hx h0
  have hker : RingHom.ker (algebraMap A (ResidueField A)) = maximalIdeal A := by
    ext y
    simp [RingHom.mem_ker, ResidueField.algebraMap_eq, residue_eq_zero_iff]
  have hk : x ∈ RingHom.ker (algebraMap A (ResidueField A)) := hker ▸ hx
  have hinj := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.kerCotangentToTensorInjective.{u} p A
  have h1 : KaehlerDifferential.kerCotangentToTensor (ZMod p) A (ResidueField A)
      ((RingHom.ker (algebraMap A (ResidueField A))).toCotangent ⟨x, hk⟩) =
      KaehlerDifferential.kerCotangentToTensor (ZMod p) A (ResidueField A) 0 := by
    rw [KaehlerDifferential.kerCotangentToTensor_toCotangent, map_zero]
    exact h0
  have h2 := hinj h1
  rw [Ideal.toCotangent_eq_zero] at h2
  have h3 : x ∈ RingHom.ker (algebraMap A (ResidueField A)) ^ 2 := h2
  rwa [hker] at h3

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity
