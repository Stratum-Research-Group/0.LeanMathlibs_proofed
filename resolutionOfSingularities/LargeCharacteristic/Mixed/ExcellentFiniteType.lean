import LargeCharacteristic.StatementExcellent
import LargeCharacteristic.Mixed.GRingMixed
import LargeCharacteristic.Excellent.GRingStable
import LargeCharacteristic.Excellent.FiniteTypeStable

noncomputable section

universe u

namespace LargeCharacteristic.Mixed

theorem excellentFiniteType_isExcellentRing {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.FiniteType R S] (h : IsExcellentRing R) : IsExcellentRing S := by
  have := h.1
  obtain ⟨n, f, hf⟩ :=
    Algebra.FiniteType.iff_quotient_mvPolynomial''.1 (inferInstance : Algebra.FiniteType R S)
  refine ⟨Algebra.FiniteType.isNoetherianRing R S, ?_, Excellent.finiteTypeStable_jTwo h.2.2.1,
    Excellent.finiteTypeStable_universallyCatenary h.2.2.2⟩
  exact Excellent.gRingStable_ringEquiv (RingHom.quotientKerEquivOfSurjective hf)
    (Excellent.gRingStable_quotient _ (gRingMixed_mvPolynomial h.2.1 n))

end LargeCharacteristic.Mixed

end
