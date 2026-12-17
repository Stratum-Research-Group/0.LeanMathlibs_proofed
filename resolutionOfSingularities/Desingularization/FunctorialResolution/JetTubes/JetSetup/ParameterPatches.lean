import Desingularization.FunctorialResolution.JetTubes.JetSetup.PatchDataOfCenters
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] {S : JetSetup k A K Q q m}

section
variable [Desingularization.PerfectBaseField k]

theorem patchDataOf_baseChart (P : S.PatchParameters) : (patchDataOf P).baseChart = localizedChart P.embed_ne_zero P.localizer := rfl
theorem patchDataOf_outerDenominator (P : S.PatchParameters) : (patchDataOf P).outerDenominator = S.baseEmbedding P.polynomial := rfl
theorem patchDataOf_innerDenominator (P : S.PatchParameters) : (patchDataOf P).innerDenominator = toField P.embed_ne_zero P.localizer := rfl

theorem isPatchOf_of_get_eq (L : List S.PatchData) (a : Fin (ofPatchDataList L).numPatches) (P : S.PatchParameters) (hget : L.get a = patchDataOf P) :
    (ofPatchDataList L).IsStandardPatch a P.polynomial P.embed_ne_zero P.chartMap P.firstIdeal P.secondIdeal P.localizer P.toField_localizer_ne_zero P.exponent P.leftIdeal P.rightIdeal := by
  have hD0 : (ofPatchDataList L).blowupChart a = idealBlowupChart P.embed_ne_zero P.firstIdeal P.localizer :=
    (ofPatchDataList_blowupChart L a).trans ((congrArg PatchData.blowupChart hget).trans (patchDataOf_blowupChart P))
  have hX0 : (ofPatchDataList L).patchRing a = localizedChart P.embed_ne_zero P.localizer :=
    (ofPatchDataList_baseChart L a).trans ((congrArg PatchData.baseChart hget).trans (patchDataOf_baseChart P))
  have haS : (ofPatchDataList L).centerSet a = (patchDataOf P).centerSet := (ofPatchDataList_center L a).trans (congrArg PatchData.centerSet hget)
  have hjS : (ofPatchDataList L).fittingSet a = (patchDataOf P).leftFactorSet := (ofPatchDataList_leftFactor L a).trans (congrArg PatchData.leftFactorSet hget)
  have hnS : (ofPatchDataList L).weightedFittingSet a = (patchDataOf P).rightFactorSet := (ofPatchDataList_rightFactor L a).trans (congrArg PatchData.rightFactorSet hget)
  have hhc : (ofPatchDataList L).firstDenominator a = S.baseEmbedding P.polynomial := (congrArg PatchData.outerDenominator hget).trans (patchDataOf_outerDenominator P)
  have hbc : (ofPatchDataList L).secondDenominator a = toField P.embed_ne_zero P.localizer := (congrArg PatchData.innerDenominator hget).trans (patchDataOf_innerDenominator P)
  refine ⟨P.polynomial_mem, P.chart_map_spec, P.parameter_pow_mem_first_ideal, P.blowup_chart_characterization, P.localizer_mem_second_ideal, P.ideals_property, hhc, hbc, hX0, hD0, ?_, ?_, ?_⟩
  · exact (congrArg₂ (fun A X => _root_.Desingularization.LogRegularModels.spanIn A X) hX0 haS).trans ((patchDataOf_center_span P).trans
      (congrArg (fun A => _root_.Desingularization.LogRegularModels.spanIn A (insert (S.tCoordinate ^ S.innerBound) (toField P.embed_ne_zero '' (P.firstIdeal : Set (S.DilatationPolynomialRing P.polynomial))))) hX0.symm))
  · exact (congrArg₂ (fun A X => _root_.Desingularization.LogRegularModels.spanIn A X) hD0 hjS).trans ((patchDataOf_leftFactor_span P).trans
      (congrArg (fun A => _root_.Desingularization.LogRegularModels.spanIn A (blowupRingToField P.embed_ne_zero P.firstIdeal P.localizer P.toField_localizer_ne_zero '' (P.leftIdeal : Set (S.normalizedChart P.polynomial P.firstIdeal P.localizer)))) hD0.symm))
  · exact (congrArg₂ (fun A X => _root_.Desingularization.LogRegularModels.spanIn A X) hD0 hnS).trans ((patchDataOf_rightFactor_span P).trans
      (congrArg (fun A => _root_.Desingularization.LogRegularModels.spanIn A (blowupRingToField P.embed_ne_zero P.firstIdeal P.localizer P.toField_localizer_ne_zero '' (P.rightIdeal : Set (S.normalizedChart P.polynomial P.firstIdeal P.localizer)))) hD0.symm))

theorem isParameterPatch_of_get_eq (L : List S.PatchData) (a : Fin (ofPatchDataList L).numPatches) (hget : L.get a = S.parameterPatch) :
    (ofPatchDataList L).IsTrivialPatch a := by
  have hjS : (ofPatchDataList L).fittingSet a = (S.parameterPatch).leftFactorSet := (ofPatchDataList_leftFactor L a).trans (congrArg PatchData.leftFactorSet hget)
  have hnS : (ofPatchDataList L).weightedFittingSet a = (S.parameterPatch).rightFactorSet := (ofPatchDataList_rightFactor L a).trans (congrArg PatchData.rightFactorSet hget)
  have e1 : (S.parameterPatch).outerDenominator = S.tCoordinate := rfl
  have e2 : (S.parameterPatch).innerDenominator = 1 := rfl
  have e3 : (S.parameterPatch).centerGenerators.length = 0 := rfl
  refine ⟨(congrArg PatchData.outerDenominator hget).trans e1, (congrArg PatchData.innerDenominator hget).trans e2,
    (congrArg (fun r : S.PatchData => r.centerGenerators.length) hget).trans e3, ?_, ?_⟩
  · rw [hjS]; ext x; simp [PatchData.leftFactorSet, parameterPatch]
  · rw [hnS]; ext x; simp [PatchData.rightFactorSet, parameterPatch]

theorem mem_patch_list (Ps : List S.PatchParameters) (r : S.PatchData) (hr : r ∈ S.parameterPatch :: Ps.map patchDataOf) :
    r = S.parameterPatch ∨ ∃ P ∈ Ps, r = patchDataOf P := by
  rcases List.mem_cons.1 hr with h | h
  · exact Or.inl h
  · obtain ⟨P, hP, rfl⟩ := List.mem_map.1 h
    exact Or.inr ⟨P, hP, rfl⟩

theorem good_and_fits_of_patchDataOf (T6 : S.TubeCover) (hL62 : S.SmoothChartsExist) (hGA : S.CenterSpansAgree) (hGJ : S.FactorSpansAgree) (Ps : List S.PatchParameters) :
    (ofPatchDataList (S.parameterPatch :: Ps.map patchDataOf)).IsAdmissible ∧ (ofPatchDataList (S.parameterPatch :: Ps.map patchDataOf)).AllPatchesStandardOrTrivial := by
  refine ⟨ofPatchDataList_good _ (List.cons_ne_nil _ _) (fun r hr => ?_) (fun r hr r' hr' => ?_), fun a => ?_⟩
  · rcases mem_patch_list Ps r hr with rfl | ⟨P, -, rfl⟩
    · exact parameterPatch_wellFormed
    · exact patchDataOf_wellFormed P
  · rcases mem_patch_list Ps r hr with rfl | ⟨P, -, rfl⟩ <;>
      rcases mem_patch_list Ps r' hr' with rfl | ⟨P', -, rfl⟩
    · exact compatible_parameterPatch_self
    · exact compatible_parameterPatch_patchDataOf P'
    · exact _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.PatchData.Compatible.symm (compatible_parameterPatch_patchDataOf P)
    · exact compatible_patchDataOf T6 hL62 hGA hGJ P P'
  · rcases mem_patch_list Ps _ (List.get_mem _ a) with h | ⟨P, -, h⟩
    · exact Or.inl (isParameterPatch_of_get_eq (S.parameterPatch :: Ps.map patchDataOf) a h)
    · exact Or.inr ⟨P.polynomial, P.embed_ne_zero, P.chartMap, P.firstIdeal, P.secondIdeal, P.localizer, P.toField_localizer_ne_zero, P.exponent, P.leftIdeal, P.rightIdeal,
        isPatchOf_of_get_eq (S.parameterPatch :: Ps.map patchDataOf) a P h⟩

theorem exists_parameter_patch_index (Ps : List S.PatchParameters) : ∃ a, (ofPatchDataList (S.parameterPatch :: Ps.map patchDataOf)).IsTrivialPatch a :=
  ⟨⟨0, List.length_pos_iff.2 (List.cons_ne_nil _ _)⟩, isParameterPatch_of_get_eq (S.parameterPatch :: Ps.map patchDataOf) _ rfl⟩

theorem exists_isPatchOf_of_mem (Ps : List S.PatchParameters) (P : S.PatchParameters) (hP : P ∈ Ps) :
    ∃ a, (ofPatchDataList (S.parameterPatch :: Ps.map patchDataOf)).IsStandardPatch a P.polynomial P.embed_ne_zero P.chartMap P.firstIdeal P.secondIdeal P.localizer P.toField_localizer_ne_zero P.exponent P.leftIdeal P.rightIdeal := by
  obtain ⟨a, ha⟩ := List.mem_iff_get.1 (List.mem_cons_of_mem _ (List.mem_map.2 ⟨P, hP, rfl⟩) :
    patchDataOf P ∈ S.parameterPatch :: Ps.map patchDataOf)
  exact ⟨a, isPatchOf_of_get_eq (S.parameterPatch :: Ps.map patchDataOf) a P ha⟩

theorem denominators_satisfy_of_patch_list (Hm : S.AmbientFunctionField → Prop) (H0 : Hm 1) (hT : Hm S.tCoordinate) (Ps : List S.PatchParameters)
    (hPs : ∀ P ∈ Ps, Hm (S.baseEmbedding P.polynomial) ∧ Hm (toField P.embed_ne_zero P.localizer)) (a : Fin (ofPatchDataList (S.parameterPatch :: Ps.map patchDataOf)).numPatches) :
    Hm ((ofPatchDataList (S.parameterPatch :: Ps.map patchDataOf)).firstDenominator a) ∧ Hm ((ofPatchDataList (S.parameterPatch :: Ps.map patchDataOf)).secondDenominator a) := by
  rcases mem_patch_list Ps _ (List.get_mem _ a) with h | ⟨P, hP, h⟩
  · exact ⟨(congrArg (fun r : S.PatchData => Hm r.outerDenominator) h).mpr hT,
      (congrArg (fun r : S.PatchData => Hm r.innerDenominator) h).mpr H0⟩
  · exact ⟨(congrArg (fun r : S.PatchData => Hm r.outerDenominator) h).mpr (hPs P hP).1,
      (congrArg (fun r : S.PatchData => Hm r.innerDenominator) h).mpr (hPs P hP).2⟩

end

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
