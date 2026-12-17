import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalLogResolutionWithDivisorsDefs
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CompletionNoetherianComplete
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.FrobeniusFiniteTransport

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

theorem isFrobeniusFinite_of_ringEquiv {K L : Type u} [Field K] [Field L] (p : ℕ) [Fact p.Prime] [CharP K p] [CharP L p]
    (e : K ≃+* L) (h : IsFrobeniusFinite p K) : IsFrobeniusFinite p L := by
  have heq : frobenius L p = (e : K →+* L).comp ((frobenius K p).comp (e.symm : L →+* K)) := by
    ext x
    simp [frobenius_def, map_pow]
  unfold IsFrobeniusFinite
  rw [heq]
  have h1 : (e : K →+* L).Finite := RingHom.Finite.of_surjective _ e.surjective
  have h2 : (e.symm : L →+* K).Finite := RingHom.Finite.of_surjective _ e.symm.surjective
  exact h1.comp (h.comp h2)

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.FrobeniusFiniteTransport

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.FrobeniusFiniteTransport

theorem localLogResolutionOfRegularFormalFibersPosResidueChar_of_regularCompletion (h1 : LocalLogResolutionOfRegularCompletion.{u}) (hL : LocalLogResolutionWithDivisorsOfCompletePosResidueChar.{u}) : LocalLogResolutionOfRegularFormalFibersPosResidueChar.{u} := by
  intro p _ A _ _ _ hreg _ hff
  obtain ⟨hnoeth, hcompl, ⟨e⟩⟩ := CohenStructureAndGRings.completionIsNoetherianComplete.{u} A
  have : IsNoetherianRing (CohenStructureAndGRings.LocalCompletion A) := hnoeth
  have : CharP (ResidueField (CohenStructureAndGRings.LocalCompletion A)) p :=
    charP_of_injective_ringHom (f := (e.symm : ResidueField A →+* ResidueField (CohenStructureAndGRings.LocalCompletion A)))
      e.symm.injective p
  exact h1 A hreg (hL p (CohenStructureAndGRings.LocalCompletion A) hcompl (isFrobeniusFinite_of_ringEquiv p e.symm hff))

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution
