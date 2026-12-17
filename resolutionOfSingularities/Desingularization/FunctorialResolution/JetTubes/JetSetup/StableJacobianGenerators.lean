import Desingularization.FunctorialResolution.JetTubes.JetSetup.PatchAtlas.JacobianGeneratorsOnCovers
import Desingularization.FunctorialResolution.JetTubes.JetSetup.IntegrallyClosedSpans
import Desingularization.FunctorialResolution.JetTubes.JetSetup.InitialAlgebras
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
import Desingularization.FunctorialResolution.JetTubes.JetSetup.NormalizedPatchIsomorphism
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.FunctorialResolution.JetTubes.CoefficientExtension

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

theorem stable_j_generators_of_compat (hρ : IsRepresentation S.ρ) (hNF : Desingularization.SemistableReduction.BirationalAlgebra.NormalizationFinite k) (hIS : Desingularization.FunctorialResolution.Ingredients.IntegralClosureIdealSmoothBaseChange.{u}) (hDI : S.BlowupRingEmbeds)
    (hA0 : S.CoactionPreservesBaseAlgebra hρ) (hSA : S.CenterIdealCoactionStable hρ) (hSh : S.CoactionPreservesIntegrallyClosedSpans hρ)
    (hCmp : ∀ D : S.PatchAtlas, D.IsAdmissible → D.AllPatchesStandardOrTrivial → ∀ a a', ¬ D.IsTrivialPatch a → ¬ D.IsTrivialPatch a' → PatchAtlas.JGeneratorsNormCompatible hρ D a a') :
    S.FittingIdealCoactionStable hρ := by
  intro D hD hF
  have hLoc : ∀ a a' : Fin D.numPatches, ∀ z ∈ D.blowupChart a',
      S.coaction hρ z ∈ Desingularization.FunctorialResolution.VectorExtensionGroup.localizedCoordinateRing
        S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) (S.coaction hρ (D.patchDenominator a')) :=
    PatchAtlas.coaction_blowupChart_mem_localized_blowupChart hρ hA0 hSA hD hF
  refine ⟨fun a a' => ?_, fun a a' => ?_⟩
  · by_cases ha : D.IsTrivialPatch a
    · exact PatchAtlas.stable_j_generators_of_isTPatch_left hρ hD ha (hLoc a a')
    · by_cases ha' : D.IsTrivialPatch a'
      · exact PatchAtlas.stable_j_generators_of_isTPatch_right hρ hF ha'
      · exact PatchAtlas.stable_j_generators_of_compat hNF hIS hDI hA0 hSA hD hF
          (hCmp D hD hF a a' ha ha')
  · by_cases ha : D.IsTrivialPatch a
    · exact PatchAtlas.cover_j_generators_of_isTPatch_left hρ hF ha (hLoc a a')
    · by_cases ha' : D.IsTrivialPatch a'
      · exact PatchAtlas.cover_j_generators_of_isTPatch_right hρ hD ha'
      · exact PatchAtlas.cover_j_generators_of_compat hNF hDI hA0 hSA hSh hD hF
          (hCmp D hD hF a a' ha ha')

theorem stable_j_generators_of_compat_of_perfect [Desingularization.PerfectBaseField k] (hρ : IsRepresentation S.ρ) (hIS : Desingularization.FunctorialResolution.Ingredients.IntegralClosureIdealSmoothBaseChange.{u})
    (hSA : S.CenterIdealCoactionStable hρ)
    (hCmp : ∀ D : S.PatchAtlas, D.IsAdmissible → D.AllPatchesStandardOrTrivial → ∀ a a', ¬ D.IsTrivialPatch a → ¬ D.IsTrivialPatch a' → PatchAtlas.JGeneratorsNormCompatible hρ D a a') :
    S.FittingIdealCoactionStable hρ := by
  exact S.stable_j_generators_of_compat hρ
    (Desingularization.SemistableReduction.BirationalAlgebra.normalizationFinite k) hIS
    S.normalizedPatch_iso (S.initialAlgebra_invariant hρ) hSA
    (S.coaction_preserves_integrallyClosed_spans hρ hIS hSA (S.initialAlgebra_invariant hρ)) hCmp

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
