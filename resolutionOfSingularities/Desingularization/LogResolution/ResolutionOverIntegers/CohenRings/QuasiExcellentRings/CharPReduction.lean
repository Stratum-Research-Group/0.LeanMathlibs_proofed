import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.LocalResolutionReduction
import Desingularization.HironakaResolution.Blowup.BlowupCoproduct
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

namespace ReductionToStalks

theorem isFrobeniusFinite_of_ringEquiv {K L : Type u} [Field K] [Field L] (p : ℕ) [Fact p.Prime] [CharP K p]
    [CharP L p] (e : K ≃+* L) (h : IsFrobeniusFinite p K) : IsFrobeniusFinite p L := by
  unfold IsFrobeniusFinite at *
  have hfrob : frobenius L p =
      (e : K →+* L).comp ((frobenius K p).comp (e.symm : L →+* K)) := by
    ext x
    simp [frobenius_def]
  rw [hfrob]
  exact (RingHom.Finite.of_surjective _ e.surjective).comp
    (h.comp (RingHom.Finite.of_surjective _ e.symm.surjective))

end ReductionToStalks

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings
