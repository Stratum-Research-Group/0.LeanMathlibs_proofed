import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.JacobianNormLowerBound
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.MonomialDivisibility
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension IsLocalRing
universe u

namespace IsUnitMulMonomialOfNormGe

theorem prod_pow_ne_zero {R : Type u} [CommRing R] [IsLocalRing R] [IsDomain R] {s : ℕ} (x : Fin s → R)
    (hx : IsPartOfRegularSystemOfParameters x) (μ : Fin s → ℕ) : ∏ l, x l ^ μ l ≠ 0 := by
  obtain ⟨hm, hli⟩ := hx
  rw [Finset.prod_ne_zero_iff]
  intro l _
  apply pow_ne_zero
  intro h0
  apply hli.ne_zero l
  have : (⟨x l, hm l⟩ : maximalIdeal R) = 0 := Subtype.ext h0
  rw [this, map_zero]

end IsUnitMulMonomialOfNormGe

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
