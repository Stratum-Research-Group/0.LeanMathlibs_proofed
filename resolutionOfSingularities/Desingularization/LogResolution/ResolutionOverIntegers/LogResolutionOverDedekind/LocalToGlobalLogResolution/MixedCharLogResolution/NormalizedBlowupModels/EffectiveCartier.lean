import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.SeparatingBlowupPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.LocallyPrincipalLift
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalStrictNormalCrossings.BlowupRestrictionIso
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

theorem isEffectiveCartierOfMul : IsEffectiveCartierOfMul.{u} := by
  intro X _ I J h
  have h' : Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (J * I) := by
    rw [mul_comm]
    exact h
  exact Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.LocallyPrincipalLift.isLocallyPrincipalNonZeroDivisor_right_of_mul h'

theorem isEffectiveCartierComap : IsEffectiveCartierComap.{u} := by
  intro X Y _ _ g hg I hI
  refine Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.BlowupPreimage.isLocallyGeneratedByNonZeroDivisor_comap I hI g (fun V hV => ⟨genericPoint Y, ?_⟩)
  obtain ⟨x, hx⟩ := hV
  have h1 : genericPoint X ∈ V := (genericPoint_specializes x).mem_open V.isOpen hx
  show g.base (genericPoint Y) ∈ V
  rw [hg]
  exact h1

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties
