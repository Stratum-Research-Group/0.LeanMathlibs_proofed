import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.CompleteIntersectionPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.EffectiveCartierBlowup.LogResolutionOverCompleteLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharZeroCompleteIntersection.CohenStructureTheorem
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

open Desingularization.LogResolution.JacobianResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.SpecIdealSheaf Desingularization.LogResolution.CharZeroEmbeddedResolution Desingularization.Blowup in
theorem logResolutionOverCompleteLocalRing_of_logResolutionOverPowerSeries (hT : LogResolutionOverPowerSeries.{u}) : LogResolutionOverCompleteLocalRing.{u} := by
  intro A _ _ _ hA hch X f _ _ hX E hE hmE m D hD hL V hV
  obtain ⟨m₀, φ, hφs, hφX⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.cohenStructureTheoremCharZero A hA hch
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := {}
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom φ)) :=
    IsClosedImmersion.spec_of_surjective _ hφs
  refine hT (ResidueField A) m₀ X (f ≫ Spec.map (CommRingCat.ofHom φ)) hX E hE
    (fun i => ?_) m D hD hL V hV
  rw [Scheme.IdealSheafData.comap_comp, comap_specIdealSheaf_specMap]
  refine le_trans ?_ hmE
  apply Scheme.IdealSheafData.comap_mono
  apply specIdealSheaf_mono
  rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
  exact hφX i

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
