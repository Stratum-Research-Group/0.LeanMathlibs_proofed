import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CompleteLocalResolutionReduction
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ProjectiveSpaceBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ProjIsProper
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.NormalizationAndLocalizationAtPrimes
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.ProperBirationalComposition
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

theorem isProjOverCompSurjective : IsProjOverCompSurjective.{u} := by
  intro R A _ _ φ hφ X f ⟨N, j, hj, hjf⟩
  have hPN := NormalizationAndResolution.ProjectiveSpaceBaseChange.isPullback_projectiveSpaceOfDim φ N
  have hS : IsClosedImmersion (Spec.map (CommRingCat.ofHom φ)) :=
    IsClosedImmersion.spec_of_surjective _ hφ
  have hm : IsClosedImmersion (NormalizationAndResolution.ProjectiveSpaceBaseChange.projectiveSpaceBaseChangeMap φ N) :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) hPN.flip hS
  refine ⟨N, j ≫ NormalizationAndResolution.ProjectiveSpaceBaseChange.projectiveSpaceBaseChangeMap φ N, inferInstance, ?_⟩
  rw [Category.assoc, hPN.w, ← Category.assoc, hjf]

theorem isNoetherianOfProjective : IsNoetherianOfProjective.{u} := by
  intro R _ _ X f hf
  have : IsProper f := NormalizationAndResolution.projOverIsProper f hf
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  exact {}

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings
