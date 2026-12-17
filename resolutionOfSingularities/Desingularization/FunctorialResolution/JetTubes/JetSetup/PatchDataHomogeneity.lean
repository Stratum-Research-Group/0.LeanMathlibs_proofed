import Desingularization.FunctorialResolution.JetTubes.HomogeneousGenerators.ExistenceOfHomogeneousGenerators
import Desingularization.FunctorialResolution.JetTubes.JetSetup.PatchAtlas.IsAdmissibleGeneratorReplacement.GeneratorReplacement
import Desingularization.FunctorialResolution.JetTubes.JetSetup.GradedGenerators
import Desingularization.FunctorialResolution.JetTubes.JetSetup.GradedChartAlgebras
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

open MvPolynomial Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.FunctorialResolution.JetTubes.CoefficientExtension Desingularization.FunctorialResolution.JetTubes.HomogeneousGenerators

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

open PatchAtlas in
theorem patch_data_homogeneity [Desingularization.PerfectBaseField k] (hρ : IsRepresentation S.ρ) : S.ExistsHomogeneousAtlas hρ := by
  intro D hadm hstd hcov hden hstab
  have hgen := S.graded_generators hρ
  have hinv := S.graded_chart_algebra hρ
  have hpd : ∀ a, SemistableReduction.BirationalAlgebra.IsHomogeneous (S.coactionGrading hρ)
      (D.patchDenominator a) := fun a =>
    ParameterChart.homogeneous_mul (S := S)
      (ParameterChart.homogeneous_pow (S := S) (hden a).1 _) (hden a).2
  have hpdB : ∀ a, D.patchDenominator a ∈ D.patchRing a := fun a =>
    base_le_baseChart a (patchDenominator_mem_base hadm a)
  have hpdI : ∀ a, (D.patchDenominator a)⁻¹ ∈ D.patchRing a := fun a =>
    patchDenominator_inv_mem_baseChart a
  have hone : SemistableReduction.BirationalAlgebra.IsHomogeneous (S.coactionGrading hρ) 1 :=
    ⟨0, (S.coactionGrading hρ).2⟩
  
  have hc0 : ∀ a, ∃ G', G'.Finite ∧ G' ⊆ ↑(D.patchRing a) ∧
      (∀ f ∈ G', SemistableReduction.BirationalAlgebra.IsHomogeneous (S.coactionGrading hρ) f) ∧
      Desingularization.LogRegularModels.spanIn (D.patchRing a) G' =
        Desingularization.LogRegularModels.spanIn (D.patchRing a)
          ({S.tCoordinate ^ S.innerBound} ∪ Set.range (D.centerGenerator a)) := by
    intro a
    have h := hgen (D.patchRing a) (D.patchDenominator a) (D.centerSet a)
      (hinv D hadm hstd a (hden a).1 (hden a).2).1 (hpd a) (hpdB a) (hpdI a)
      (hadm.center_subset_baseChart a) ((Set.finite_range _).insert _)
      (fun s hs => hstab.center_stable a a s hs)
    simpa only [PatchAtlas.centerSet, Set.insert_eq] using h
  choose na ag hag using fun a =>
    exists_homogeneous_generators (S.coactionGrading hρ) (D.patchRing a)
      {S.tCoordinate ^ S.innerBound} (D.centerGenerator a) (hc0 a)
  have hcs : ∀ (nj : Fin D.numPatches → ℕ) (jg : (a : Fin D.numPatches) → Fin (nj a) → S.AmbientFunctionField)
      (nn : Fin D.numPatches → ℕ) (ng : (a : Fin D.numPatches) → Fin (nn a) → S.AmbientFunctionField)
      (a : Fin D.numPatches),
      Desingularization.LogRegularModels.spanIn (D.patchRing a)
          ((D.replaceGenerators na ag nj jg nn ng).centerSet a) =
        Desingularization.LogRegularModels.spanIn (D.patchRing a) (D.centerSet a) := by
    intro nj jg nn ng a
    show Desingularization.LogRegularModels.spanIn (D.patchRing a)
        (insert (S.tCoordinate ^ S.innerBound) (Set.range (ag a))) =
      Desingularization.LogRegularModels.spanIn (D.patchRing a)
        (insert (S.tCoordinate ^ S.innerBound) (Set.range (D.centerGenerator a)))
    rw [Set.insert_eq, Set.insert_eq]
    exact (hag a).2.2.2.1
  have hna : ∀ a, D.IsTrivialPatch a → na a = 0 := by
    intro a ht
    obtain ⟨-, -, h0, -, -⟩ := ht
    refine ((hag a).2.2.2.2 (fun i => absurd i.isLt ?_)).1.trans h0
    omega
  have hrep1 : D.IsAdmissibleGeneratorReplacement na ag D.numFittingGenerators D.fittingGenerator
      D.numWeightedFittingGenerators D.weightedFittingGenerator :=
    PatchAtlas.IsAdmissibleGeneratorReplacement.mk (hcs _ _ _ _) (fun _ => rfl) (fun _ => rfl)
      (fun a i => (hag a).2.2.1 i) hadm.numFittingGenerators_pos hadm.fittingGenerator_mem
      hadm.fittingGenerator_ne_zero hadm.weightedFittingGenerator_mem
      hadm.weightedFittingGenerator_ne_zero
      (fun a ht => by
        refine ⟨hna a ht, ?_, ?_⟩
        · obtain ⟨-, -, -, hf, -⟩ := ht
          exact hf
        · obtain ⟨-, -, -, -, hw⟩ := ht
          exact hw)
  
  have hbinv : ∀ a, (S.coactionGrading hρ).IsInvariant (D.blowupChart a) := by
    intro a
    have h := (hinv _ (good_replaceGenerators hadm hrep1) (fits_replaceGenerators hrep1 hstd) a
      (hden a).1 (hden a).2).2 (fun i => (hag a).1 i)
    rwa [patchRing_replaceGenerators D (hcs _ _ _ _) a] at h
  have hpdB' : ∀ a, D.patchDenominator a ∈ D.blowupChart a := fun a =>
    hadm.baseChart_le_blowupChart a (hpdB a)
  have hpdI' : ∀ a, (D.patchDenominator a)⁻¹ ∈ D.blowupChart a := fun a =>
    hadm.baseChart_le_blowupChart a (hpdI a)
  
  have hf0 : ∀ a, ∃ G', G'.Finite ∧ G' ⊆ ↑(D.blowupChart a) ∧
      (∀ f ∈ G', SemistableReduction.BirationalAlgebra.IsHomogeneous (S.coactionGrading hρ) f) ∧
      Desingularization.LogRegularModels.spanIn (D.blowupChart a) G' =
        Desingularization.LogRegularModels.spanIn (D.blowupChart a)
          (∅ ∪ Set.range (D.fittingGenerator a)) := by
    intro a
    have h := hgen (D.blowupChart a) (D.patchDenominator a) (D.fittingSet a) (hbinv a) (hpd a)
      (hpdB' a) (hpdI' a) (by rintro _ ⟨j, rfl⟩; exact hadm.fittingGenerator_mem a j)
      (Set.finite_range _) (fun s hs => hstab.left_factor_stable a a s hs)
    simpa only [PatchAtlas.fittingSet, Set.empty_union] using h
  choose nj jg hjg using fun a =>
    exists_homogeneous_generators (S.coactionGrading hρ) (D.blowupChart a) ∅
      (D.fittingGenerator a) (hf0 a)
  
  have hw0 : ∀ a, ∃ G', G'.Finite ∧ G' ⊆ ↑(D.blowupChart a) ∧
      (∀ f ∈ G', SemistableReduction.BirationalAlgebra.IsHomogeneous (S.coactionGrading hρ) f) ∧
      Desingularization.LogRegularModels.spanIn (D.blowupChart a) G' =
        Desingularization.LogRegularModels.spanIn (D.blowupChart a)
          (∅ ∪ Set.range (D.weightedFittingGenerator a)) := by
    intro a
    have h := hgen (D.blowupChart a) (D.patchDenominator a) (D.weightedFittingSet a) (hbinv a)
      (hpd a) (hpdB' a) (hpdI' a)
      (by rintro _ ⟨e, rfl⟩; exact hadm.weightedFittingGenerator_mem a e)
      (Set.finite_range _) (fun s hs => hstab.right_factor_stable a a s hs)
    simpa only [PatchAtlas.weightedFittingSet, Set.empty_union] using h
  choose nn ng hng using fun a =>
    exists_homogeneous_generators (S.coactionGrading hρ) (D.blowupChart a) ∅
      (D.weightedFittingGenerator a) (hw0 a)
  have hnj : ∀ a, 0 < nj a := by
    intro a
    by_contra hlt
    have hempty : Set.range (jg a) = ∅ := by
      rw [Set.range_eq_empty_iff]
      exact ⟨fun i => by have := i.isLt; omega⟩
    have hmem : D.fittingGenerator a ⟨0, hadm.numFittingGenerators_pos a⟩ ∈
        Desingularization.LogRegularModels.spanIn (D.blowupChart a) (∅ ∪ Set.range (jg a)) := by
      rw [(hjg a).2.2.2.1]
      exact mem_spanIn_of_mem (Or.inr ⟨_, rfl⟩)
    rw [hempty, Set.empty_union] at hmem
    exact hadm.fittingGenerator_ne_zero a _ (eq_zero_of_mem_spanIn_empty hmem)
  have hjt : ∀ a, D.IsTrivialPatch a → Set.range (jg a) = {1} := by
    intro a ht
    obtain ⟨-, -, -, hf, -⟩ := ht
    have hf' : Set.range (D.fittingGenerator a) = {1} := hf
    have hall : ∀ j, D.fittingGenerator a j = 1 := fun j => by
      have h : D.fittingGenerator a j ∈ Set.range (D.fittingGenerator a) := ⟨j, rfl⟩
      rw [hf'] at h
      exact h
    rw [((hjg a).2.2.2.2 (fun j => by
      rw [hall j]
      exact ⟨hone, one_ne_zero, Subalgebra.one_mem _⟩)).2, hf']
  have hnt : ∀ a, D.IsTrivialPatch a → Set.range (ng a) = {1} := by
    intro a ht
    obtain ⟨-, -, -, -, hw⟩ := ht
    have hw' : Set.range (D.weightedFittingGenerator a) = {1} := hw
    have hall : ∀ e, D.weightedFittingGenerator a e = 1 := fun e => by
      have h : D.weightedFittingGenerator a e ∈ Set.range (D.weightedFittingGenerator a) := ⟨e, rfl⟩
      rw [hw'] at h
      exact h
    rw [((hng a).2.2.2.2 (fun e => by
      rw [hall e]
      exact ⟨hone, one_ne_zero, Subalgebra.one_mem _⟩)).2, hw']
  have hrep : D.IsAdmissibleGeneratorReplacement na ag nj jg nn ng :=
    PatchAtlas.IsAdmissibleGeneratorReplacement.mk (hcs _ _ _ _)
      (fun a => by
        show Desingularization.LogRegularModels.spanIn (D.blowupChart a) (Set.range (jg a)) =
          Desingularization.LogRegularModels.spanIn (D.blowupChart a) (Set.range (D.fittingGenerator a))
        simpa only [Set.empty_union] using (hjg a).2.2.2.1)
      (fun a => by
        show Desingularization.LogRegularModels.spanIn (D.blowupChart a) (Set.range (ng a)) =
          Desingularization.LogRegularModels.spanIn (D.blowupChart a)
            (Set.range (D.weightedFittingGenerator a))
        simpa only [Set.empty_union] using (hng a).2.2.2.1)
      (fun a i => (hag a).2.2.1 i) hnj (fun a j => (hjg a).2.2.1 j) (fun a j => (hjg a).2.1 j)
      (fun a e => (hng a).2.2.1 e) (fun a e => (hng a).2.1 e)
      (fun a ht => ⟨hna a ht, hjt a ht, hnt a ht⟩)
  refine ⟨D.replaceGenerators na ag nj jg nn ng, good_replaceGenerators hadm hrep,
    fits_replaceGenerators hrep hstd, covers_replaceGenerators hrep hcov, ?_,
    groupStable_replaceGenerators hadm hrep (extendedCoaction_tVar _ _ _) hstab⟩
  exact PatchAtlas.IsHomogeneous.mk (S.isGraded_chartAlgebra hρ) (S.isHomogeneous_T hρ)
    (fun a => (hden a).1) (fun a => (hden a).2) (fun a i => (hag a).1 i) (fun a j => (hjg a).1 j)
    (fun a e => (hng a).1 e)

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
