import Desingularization.FunctorialResolution.JetTubes.JetSetup.PatchAtlas.BlowupChartPoints
import Desingularization.Statements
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

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.Functorial.StableCharts Desingularization.FunctorialResolution.JetTubes.CoefficientExtension MvPolynomial

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] {S : JetSetup k A K Q q m}

namespace PatchAtlas

variable {D : S.PatchAtlas} (hρ : IsRepresentation S.ρ)

theorem action_relation_of_coords (a a' : Fin D.numPatches) (h' : S.GroupFunctionField)
    (hα : ∀ z ∈ D.blowupChart a', S.coaction hρ z ∈ localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) h')
    {Λ : Type u} [CommRing Λ] [Algebra k Λ] (y : localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) h' →ₐ[k] Λ)
    (ξ₁ ξ₂ : S.ParameterRing →ₐ[k] Λ)
    (h1T : S.tValue ξ₁ = y (blowupChartToLocalizedGroupRing a h' ⟨S.tCoordinate, mem_patchRing_T a⟩))
    (h1c : ∀ l, S.constantValues ξ₁ l = y (blowupChartToLocalizedGroupRing a h' ⟨S.ambientCoordinate (Sum.inl l), coord_mem_blowupChart a _⟩))
    (h1x : ∀ j, S.xValues ξ₁ j = y (blowupChartToLocalizedGroupRing a h' ⟨S.ambientCoordinate (Sum.inr (Sum.inr j)), coord_mem_blowupChart a _⟩))
    (h2T : S.tValue ξ₂ = y (translatedBlowupChartMap hρ a a' h' hα ⟨S.tCoordinate, mem_patchRing_T a'⟩))
    (h2c : ∀ l, S.constantValues ξ₂ l = y (translatedBlowupChartMap hρ a a' h' hα ⟨S.ambientCoordinate (Sum.inl l), coord_mem_blowupChart a' _⟩))
    (h2x : ∀ j, S.xValues ξ₂ j = y (translatedBlowupChartMap hρ a a' h' hα ⟨S.ambientCoordinate (Sum.inr (Sum.inr j)), coord_mem_blowupChart a' _⟩)) :
    S.tValue ξ₂ = (WeightComponents.firstUnitPoint (groupRing_le_localizedGroupRing a h') y : Λ) * S.tValue ξ₁ ∧
    S.constantValues ξ₂ = (representationEval S.ρ (WeightComponents.groupPoint (groupRing_le_localizedGroupRing a h') y) (WeightComponents.firstUnitPoint (groupRing_le_localizedGroupRing a h') y) (WeightComponents.secondUnitPoint (groupRing_le_localizedGroupRing a h') y)).mulVec (S.constantValues ξ₁) +
      ((WeightComponents.firstUnitPoint (groupRing_le_localizedGroupRing a h') y : Λ) * S.tValue ξ₁) ^ S.M • WeightComponents.firstTranslationPoint (groupRing_le_localizedGroupRing a h') y ∧
    S.xValues ξ₂ = Matrix.vecMul (S.xValues ξ₁) ((WeightComponents.groupPoint (groupRing_le_localizedGroupRing a h') y)⁻¹ : GL (Fin S.jetData.rank) Λ) +
      ((WeightComponents.firstUnitPoint (groupRing_le_localizedGroupRing a h') y : Λ) * S.tValue ξ₁) ^ S.M • WeightComponents.secondTranslationPoint (groupRing_le_localizedGroupRing a h') y := by
  have key' : ∀ v, y (translatedBlowupChartMap hρ a a' h' hα ⟨S.ambientCoordinate v, coord_mem_blowupChart a' v⟩) =
      S.actOnPoint (WeightComponents.groupPoint (groupRing_le_localizedGroupRing a h') y)
        (WeightComponents.firstUnitPoint (groupRing_le_localizedGroupRing a h') y)
        (WeightComponents.secondUnitPoint (groupRing_le_localizedGroupRing a h') y)
        (WeightComponents.firstTranslationPoint (groupRing_le_localizedGroupRing a h') y)
        (WeightComponents.secondTranslationPoint (groupRing_le_localizedGroupRing a h') y)
        (S.pointValues ξ₁) v := by
    intro v
    have hP : (fun w => y (blowupChartToLocalizedGroupRing a h' ⟨S.ambientCoordinate w, coord_mem_blowupChart a w⟩)) =
        S.pointValues ξ₁ := by
      funext w
      rcases w with l | ⟨⟨⟩⟩ | j
      · exact (h1c l).symm
      · exact h1T.symm
      · exact (h1x j).symm
    rw [apply_translatedBlowupChartMap_coord hρ a a' h' hα y v, hP]
  refine ⟨h2T.trans (key' (Sum.inr (Sum.inl ()))), ?_, ?_⟩
  · funext l
    exact (h2c l).trans (key' (Sum.inl l))
  · funext j
    exact (h2x j).trans (key' (Sum.inr (Sum.inr j)))

theorem norm_action_T_eq (a a' : Fin D.numPatches) (h' : S.GroupFunctionField)
    (hα : ∀ z ∈ D.blowupChart a', S.coaction hρ z ∈ localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) h')
    {κ : Type u} [Field κ] [Algebra k κ] (y : localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) h' →ₐ[k] HahnRing κ) :
    y (translatedBlowupChartMap hρ a a' h' hα ⟨S.tCoordinate, mem_patchRing_T a'⟩) =
      y (blowupChartToLocalizedGroupRing a h' ⟨S.tCoordinate, mem_patchRing_T a⟩) * ((WeightComponents.firstUnitPoint (groupRing_le_localizedGroupRing a h') y : (HahnRing κ)ˣ) : HahnRing κ) ∧
    hahnNorm (y (translatedBlowupChartMap hρ a a' h' hα ⟨S.tCoordinate, mem_patchRing_T a'⟩)) = hahnNorm (y (blowupChartToLocalizedGroupRing a h' ⟨S.tCoordinate, mem_patchRing_T a⟩)) := by
  have hT : y (translatedBlowupChartMap hρ a a' h' hα ⟨S.tCoordinate, mem_patchRing_T a'⟩) =
      y (blowupChartToLocalizedGroupRing a h' ⟨S.tCoordinate, mem_patchRing_T a⟩) *
        ((WeightComponents.firstUnitPoint (groupRing_le_localizedGroupRing a h') y : (HahnRing κ)ˣ) : HahnRing κ) := by
    rw [apply_translatedBlowupChartMap_coord hρ a a' h' hα y (Sum.inr (Sum.inl ()))]
    exact mul_comm _ _
  refine ⟨hT, ?_⟩
  rw [hT, HahnNorm.hahnNorm_mul, HahnNorm.isUnit_iff_hahnNorm_eq_one.mp (Units.isUnit _), mul_one]

end PatchAtlas

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
