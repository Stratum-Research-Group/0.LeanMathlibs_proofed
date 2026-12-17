import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CohenRingEmbeddedResolution
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.QuasiExcellentResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusFiniteFiniteType

namespace PadicFrobeniusFinite

theorem finite_frobenius_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B) (p : ℕ)
    [Fact p.Prime] [CharP A p] [CharP B p] (h : (frobenius A p).Finite) : (frobenius B p).Finite := by
  have hfe : frobenius B p = (e.toRingHom.comp (frobenius A p)).comp e.symm.toRingHom := by
    ext x
    simp [frobenius_def, map_pow]
  rw [hfe]
  exact ((RingHom.Finite.of_surjective _ e.surjective).comp h).comp
    (RingHom.Finite.of_surjective _ e.symm.surjective)

end PadicFrobeniusFinite

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusFiniteFiniteType
