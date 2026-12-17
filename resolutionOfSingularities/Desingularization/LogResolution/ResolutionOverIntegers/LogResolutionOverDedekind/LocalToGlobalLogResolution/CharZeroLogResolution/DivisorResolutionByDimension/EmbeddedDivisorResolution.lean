import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.DivisorResolutionPropositions
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

namespace SncResolutionOfDivisors

theorem forall_sncResolutionOfDivisorsInDimLe (h0 : SncResolutionOfDivisorsInDimZero.{u}) (hS : SncResolutionOfDivisorsInDimSucc.{u}) (d : ℕ) : SncResolutionOfDivisorsInDimLe.{u} d := by
  induction d with
  | zero => exact h0
  | succ d ih => exact hS d ih

end SncResolutionOfDivisors

theorem embeddedResolutionOfDivisorsCharZero_of_dimZero_of_dimSucc (h0 : SncResolutionOfDivisorsInDimZero.{u}) (hS : SncResolutionOfDivisorsInDimSucc.{u}) (hD : BoundedKrullDimOfFiniteType.{u}) : EmbeddedResolutionOfDivisorsCharZero.{u} := by
  intro k _ _ X p _ _ _ ι _ B hB
  obtain ⟨d, hd⟩ := hD k X p
  exact SncResolutionOfDivisors.forall_sncResolutionOfDivisorsInDimLe h0 hS d k X p hd ι B hB

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
