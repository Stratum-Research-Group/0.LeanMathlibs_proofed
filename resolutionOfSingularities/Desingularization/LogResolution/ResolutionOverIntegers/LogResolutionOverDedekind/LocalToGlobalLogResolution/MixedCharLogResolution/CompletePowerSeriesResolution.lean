import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.MixedCharResolutionPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.ResolutionOfFrobeniusFiniteResidues
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.NormalizedBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CompleteLocalResolution
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.ProjectiveOverBaseProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.ProjectiveEmbeddedResolution
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.LocalResolutionPropertyOfComplete Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.QuasiProjective Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

theorem completeLogResolutionOfPowerSeries : CompleteLogResolutionOfPowerSeries.{u} := by
  intro hPow p _ A _ _ _ hA _ hF X f hInt hNorm hProj hp _ hreg m D hD hDs l I hI
  obtain ⟨m0, O, _, _, _, hO, φ, hφ⟩ := cohenStructureTheorem p A hA hF
  have hQP : IsQuasiProjectiveOver (f ≫ Spec.map (CommRingCat.ofHom φ)) :=
    isQuasiProjectiveOver_of_isProjectiveOver (isProjOverCompSurjective _ _ φ hφ X _ hProj)
  let Z : TopologicalSpace.Closeds X :=
    ⟨closedFiber f, (IsLocalRing.isClosed_singleton_closedPoint A).preimage f.base.hom.continuous⟩
  have hZc : ∀ x ∈ (Z : Set X), (f ≫ Spec.map (CommRingCat.ofHom φ)).base x =
      IsLocalRing.closedPoint (MvPowerSeries (Fin m0) O) := by
    intro x hx
    have h2 : f.base x = closedPoint A := hx
    rw [← specMap_base_closedPoint_of_surjective φ hφ, ← h2]
    simp only [Scheme.Hom.comp_base, TopCat.comp_app]
  obtain ⟨J', W, ν, hJZ, hNB, hL, hc⟩ :=
    hPow p (ResidueField A) hF m0 O hO X _ hInt hNorm hp hQP Z hZc hreg m D hD hDs l I hI
  obtain ⟨MM, h1, h2⟩ :=
    normalizedBlowupIsBlowup p A hA hF X f hInt hNorm ⟨X, f, 𝟙 X, hProj, inferInstance, by simp⟩ W ν J' hNB
  exact ⟨MM, W, ν, h1 ▸ hJZ, h2, hL, hc⟩

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic
