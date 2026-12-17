import Desingularization.FunctorialResolution.JetTubes.JetSetup.CenterGenerators
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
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

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

structure PatchData where
  outerDenominator : S.AmbientFunctionField
  innerDenominator : S.AmbientFunctionField
  centerGenerators : List S.AmbientFunctionField
  leftFactorGenerators : List S.AmbientFunctionField
  rightFactorGenerators : List S.AmbientFunctionField

variable {S}

namespace PatchData

variable (r : S.PatchData)

def baseChart : Subalgebra k S.AmbientFunctionField := Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.away S.normalizedBaseAlgebra r.outerDenominator) r.innerDenominator
def centerSet : Set S.AmbientFunctionField := insert (S.tCoordinate ^ S.innerBound) {x | x ∈ r.centerGenerators}
def blowupChart : Subalgebra k S.AmbientFunctionField := Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart r.baseChart r.centerSet (S.tCoordinate ^ S.innerBound)
def leftFactorSet : Set S.AmbientFunctionField := {x | x ∈ r.leftFactorGenerators}
def rightFactorSet : Set S.AmbientFunctionField := {x | x ∈ r.rightFactorGenerators}

def WellFormed : Prop :=
  r.outerDenominator ∈ S.normalizedBaseAlgebra ∧ r.outerDenominator ≠ 0 ∧ r.innerDenominator ∈ Desingularization.SemistableReduction.BirationalAlgebra.away S.normalizedBaseAlgebra r.outerDenominator ∧ r.innerDenominator ≠ 0 ∧ r.leftFactorGenerators ≠ [] ∧ (∀ x ∈ r.centerGenerators, x ∈ r.baseChart) ∧
    (∀ x ∈ r.leftFactorGenerators, x ∈ r.blowupChart ∧ x ≠ 0) ∧ (∀ x ∈ r.rightFactorGenerators, x ∈ r.blowupChart ∧ x ≠ 0)

def Compatible (r r' : S.PatchData) : Prop :=
  (∀ R, R ∈ _root_.Desingularization.LogRegularModels.spec r.baseChart → R ∈ _root_.Desingularization.LogRegularModels.spec r'.baseChart → _root_.Desingularization.LogRegularModels.spanIn R r.centerSet = _root_.Desingularization.LogRegularModels.spanIn R r'.centerSet) ∧
  (∀ R, R ∈ _root_.Desingularization.LogRegularModels.spec r.blowupChart → R ∈ _root_.Desingularization.LogRegularModels.spec r'.blowupChart → _root_.Desingularization.LogRegularModels.spanIn R r.leftFactorSet = _root_.Desingularization.LogRegularModels.spanIn R r'.leftFactorSet) ∧
  (∀ R, R ∈ _root_.Desingularization.LogRegularModels.spec r.blowupChart → R ∈ _root_.Desingularization.LogRegularModels.spec r'.blowupChart → _root_.Desingularization.LogRegularModels.spanIn R r.rightFactorSet = _root_.Desingularization.LogRegularModels.spanIn R r'.rightFactorSet)

end PatchData

def ofPatchDataList (P : List S.PatchData) : S.PatchAtlas where
  numPatches := P.length
  firstDenominator a := (P.get a).outerDenominator
  secondDenominator a := (P.get a).innerDenominator
  numCenterGenerators a := (P.get a).centerGenerators.length
  centerGenerator a i := (P.get a).centerGenerators.get i
  numFittingGenerators a := (P.get a).leftFactorGenerators.length
  fittingGenerator a j := (P.get a).leftFactorGenerators.get j
  numWeightedFittingGenerators a := (P.get a).rightFactorGenerators.length
  weightedFittingGenerator a e := (P.get a).rightFactorGenerators.get e

theorem range_list_get {α : Type*} (l : List α) : Set.range l.get = {x | x ∈ l} := by
  ext x
  simp only [Set.mem_range]
  exact List.mem_iff_get.symm

section
variable (P : List S.PatchData) (a : Fin (ofPatchDataList P).numPatches)

theorem ofPatchDataList_baseChart : (ofPatchDataList P).patchRing a = (P.get a).baseChart := rfl

theorem ofPatchDataList_center : (ofPatchDataList P).centerSet a = (P.get a).centerSet := by
  change insert (S.tCoordinate ^ S.innerBound) (Set.range (P.get a).centerGenerators.get) = _
  rw [range_list_get]
  rfl

theorem ofPatchDataList_blowupChart : (ofPatchDataList P).blowupChart a = (P.get a).blowupChart := by
  unfold PatchAtlas.blowupChart PatchData.blowupChart
  rw [ofPatchDataList_center, ofPatchDataList_baseChart]

theorem ofPatchDataList_leftFactor : (ofPatchDataList P).fittingSet a = (P.get a).leftFactorSet := by
  change Set.range (P.get a).leftFactorGenerators.get = _
  exact range_list_get _

theorem ofPatchDataList_rightFactor : (ofPatchDataList P).weightedFittingSet a = (P.get a).rightFactorSet := by
  change Set.range (P.get a).rightFactorGenerators.get = _
  exact range_list_get _

end

private theorem list_get_mem {α : Type*} (l : List α) (i : Fin l.length) : l.get i ∈ l := by
  have h := Set.mem_range_self (f := l.get) i
  rw [range_list_get] at h
  exact h

theorem ofPatchDataList_good (P : List S.PatchData) (hne : P ≠ []) (hok : ∀ r ∈ P, r.WellFormed)
    (hgl : ∀ r ∈ P, ∀ r' ∈ P, r.Compatible r') : (ofPatchDataList P).IsAdmissible := by
  have hm : ∀ a : Fin (ofPatchDataList P).numPatches, P.get a ∈ P := fun a => list_get_mem P a
  exact
    { numPatches_pos := Nat.pos_of_ne_zero fun h => hne (List.eq_nil_of_length_eq_zero h)
      firstDenominator_mem := fun a => (hok _ (hm a)).1
      firstDenominator_ne_zero := fun a => (hok _ (hm a)).2.1
      secondDenominator_mem := fun a => (hok _ (hm a)).2.2.1
      secondDenominator_ne_zero := fun a => (hok _ (hm a)).2.2.2.1
      centerGenerator_mem := fun a i =>
        (hok _ (hm a)).2.2.2.2.2.1 _ (list_get_mem (P.get a).centerGenerators i)
      numFittingGenerators_pos := fun a =>
        Nat.pos_of_ne_zero fun h => (hok _ (hm a)).2.2.2.2.1 (List.eq_nil_of_length_eq_zero h)
      fittingGenerator_mem := fun a j => by
        rw [ofPatchDataList_blowupChart]
        exact ((hok _ (hm a)).2.2.2.2.2.2.1 _ (list_get_mem (P.get a).leftFactorGenerators j)).1
      fittingGenerator_ne_zero := fun a j =>
        ((hok _ (hm a)).2.2.2.2.2.2.1 _ (list_get_mem (P.get a).leftFactorGenerators j)).2
      weightedFittingGenerator_mem := fun a e => by
        rw [ofPatchDataList_blowupChart]
        exact ((hok _ (hm a)).2.2.2.2.2.2.2 _ (list_get_mem (P.get a).rightFactorGenerators e)).1
      weightedFittingGenerator_ne_zero := fun a e =>
        ((hok _ (hm a)).2.2.2.2.2.2.2 _ (list_get_mem (P.get a).rightFactorGenerators e)).2
      centerSet_glue := fun a a' R hR hR' => by
        rw [ofPatchDataList_center, ofPatchDataList_center]
        exact (hgl _ (hm a) _ (hm a')).1 R hR hR'
      fittingSet_glue := fun a a' R hR hR' => by
        rw [ofPatchDataList_blowupChart] at hR hR'
        rw [ofPatchDataList_leftFactor, ofPatchDataList_leftFactor]
        exact (hgl _ (hm a) _ (hm a')).2.1 R hR hR'
      weightedFittingSet_glue := fun a a' R hR hR' => by
        rw [ofPatchDataList_blowupChart] at hR hR'
        rw [ofPatchDataList_rightFactor, ofPatchDataList_rightFactor]
        exact (hgl _ (hm a) _ (hm a')).2.2 R hR hR' }

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
