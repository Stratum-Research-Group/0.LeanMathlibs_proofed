import Desingularization.FunctorialResolution.JetTubes.JetSetup.PatchData.PatchData
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] {S : JetSetup k A K Q q m}

private theorem mem_of_isUnitIn {R : Subalgebra k S.AmbientFunctionField} {t : S.AmbientFunctionField} (ht : _root_.Desingularization.LogRegularModels.IsUnitIn R t) : t ∈ R := by
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn at ht
  exact ht.1

private theorem le_away_self (B : Subalgebra k S.AmbientFunctionField) (f : S.AmbientFunctionField) : B ≤ Desingularization.SemistableReduction.BirationalAlgebra.away B f := by
  intro x hx
  unfold Desingularization.SemistableReduction.BirationalAlgebra.away
  exact Algebra.subset_adjoin (Or.inl hx)

private theorem inv_mem_away_self (B : Subalgebra k S.AmbientFunctionField) (f : S.AmbientFunctionField) : f⁻¹ ∈ Desingularization.SemistableReduction.BirationalAlgebra.away B f := by
  unfold Desingularization.SemistableReduction.BirationalAlgebra.away
  exact Algebra.subset_adjoin (Or.inr rfl)

private theorem tCoordinate_mem_normalizedBaseAlgebra : S.tCoordinate ∈ S.normalizedBaseAlgebra :=
  coordinate_mem_base S (Sum.inr (Sum.inl ()))

private theorem baseChart_le_blowupChart (r : S.PatchData) : r.baseChart ≤ r.blowupChart := by
  intro x hx
  unfold PatchData.blowupChart Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart
  exact NormalizedBlowupChartDescription.le_normalize _ (Algebra.subset_adjoin (Or.inl hx))

theorem isUnitIn_pow {R : Subalgebra k S.AmbientFunctionField} {t : S.AmbientFunctionField} (ht : _root_.Desingularization.LogRegularModels.IsUnitIn R t) (n : ℕ) : _root_.Desingularization.LogRegularModels.IsUnitIn R (t ^ n) := by
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn at ht ⊢
  obtain ⟨h1, h2, h3⟩ := ht
  exact ⟨R.pow_mem h1 n, pow_ne_zero n h2, by rw [← inv_pow]; exact R.pow_mem h3 n⟩

theorem isUnitIn_one (R : Subalgebra k S.AmbientFunctionField) : _root_.Desingularization.LogRegularModels.IsUnitIn R (1 : S.AmbientFunctionField) := by
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn
  exact ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem span_insert_parameter_pow_image {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0) (𝔞 : Ideal (S.DilatationPolynomialRing h))
    (h𝔞 : S.chartParameter h ^ S.innerBound ∈ 𝔞) (R : Subalgebra k S.AmbientFunctionField) :
    _root_.Desingularization.LogRegularModels.spanIn R (insert (S.tCoordinate ^ S.innerBound) (toField hh '' (𝔞 : Set (S.DilatationPolynomialRing h)))) = _root_.Desingularization.LogRegularModels.spanIn R (toField hh '' (𝔞 : Set (S.DilatationPolynomialRing h))) := by
  have hmem : S.tCoordinate ^ S.innerBound ∈ toField hh '' (𝔞 : Set (S.DilatationPolynomialRing h)) :=
    ⟨_, h𝔞, by rw [map_pow, toField_parameter]⟩
  rw [Set.insert_eq_of_mem hmem]

section
variable [Desingularization.PerfectBaseField k]

theorem le_of_mem_spec {B R : Subalgebra k S.AmbientFunctionField} (h : R ∈ _root_.Desingularization.LogRegularModels.spec B) : B ≤ R := by
  unfold _root_.Desingularization.LogRegularModels.spec at h
  obtain ⟨p, -, rfl⟩ := h
  unfold _root_.Desingularization.LogRegularModels.localizationAt
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

variable (S) in
def parameterPatch : S.PatchData := ⟨S.tCoordinate, 1, [], [1], [1]⟩

def patchDataOf (P : S.PatchParameters) : S.PatchData :=
  ⟨S.baseEmbedding P.polynomial, toField P.embed_ne_zero P.localizer, (centerGenerators_spec P.embed_ne_zero P.firstIdeal P.localizer P.toField_localizer_ne_zero).2.1.toFinset.toList,
    generatorList P.embed_ne_zero P.firstIdeal P.localizer P.toField_localizer_ne_zero P.exponent P.leftIdeal, generatorList P.embed_ne_zero P.firstIdeal P.localizer P.toField_localizer_ne_zero P.exponent P.rightIdeal⟩

theorem parameterPatch_baseChart : (S.parameterPatch).baseChart = Desingularization.SemistableReduction.BirationalAlgebra.away (Desingularization.SemistableReduction.BirationalAlgebra.away S.normalizedBaseAlgebra S.tCoordinate) 1 := rfl

theorem parameter_mem_parameterPatch_baseChart : S.tCoordinate ∈ (S.parameterPatch).baseChart := by
  rw [parameterPatch_baseChart]
  exact le_away_self _ _ (le_away_self _ _ tCoordinate_mem_normalizedBaseAlgebra)

theorem parameter_inv_mem_parameterPatch_baseChart : S.tCoordinate⁻¹ ∈ (S.parameterPatch).baseChart := by
  rw [parameterPatch_baseChart]
  exact le_away_self _ _ (inv_mem_away_self _ _)

theorem isUnitIn_parameter_of_mem_spec_baseChart {R : Subalgebra k S.AmbientFunctionField} (hR : R ∈ _root_.Desingularization.LogRegularModels.spec (S.parameterPatch).baseChart) : _root_.Desingularization.LogRegularModels.IsUnitIn R S.tCoordinate := by
  have hle := le_of_mem_spec hR
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn
  exact ⟨hle parameter_mem_parameterPatch_baseChart, S.parameter_ne_zero, hle parameter_inv_mem_parameterPatch_baseChart⟩

theorem isUnitIn_parameter_of_mem_spec_blowupChart {R : Subalgebra k S.AmbientFunctionField} (hR : R ∈ _root_.Desingularization.LogRegularModels.spec (S.parameterPatch).blowupChart) : _root_.Desingularization.LogRegularModels.IsUnitIn R S.tCoordinate := by
  have hle := (baseChart_le_blowupChart S.parameterPatch).trans (le_of_mem_spec hR)
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn
  exact ⟨hle parameter_mem_parameterPatch_baseChart, S.parameter_ne_zero, hle parameter_inv_mem_parameterPatch_baseChart⟩

theorem parameterPatch_wellFormed : (S.parameterPatch).WellFormed := by
  unfold PatchData.WellFormed
  refine ⟨tCoordinate_mem_normalizedBaseAlgebra, S.parameter_ne_zero, Subalgebra.one_mem _, one_ne_zero, List.cons_ne_nil _ _, ?_, ?_, ?_⟩
  · intro x hx
    change x ∈ ([] : List S.AmbientFunctionField) at hx
    simp at hx
  · intro x hx
    change x ∈ [(1 : S.AmbientFunctionField)] at hx
    rw [List.mem_singleton] at hx
    subst hx
    exact ⟨Subalgebra.one_mem _, one_ne_zero⟩
  · intro x hx
    change x ∈ [(1 : S.AmbientFunctionField)] at hx
    rw [List.mem_singleton] at hx
    subst hx
    exact ⟨Subalgebra.one_mem _, one_ne_zero⟩

theorem patchDataOf_centerSet (P : S.PatchParameters) : (patchDataOf P).centerSet = insert (S.tCoordinate ^ S.innerBound) (centerGenerators P.embed_ne_zero P.firstIdeal P.localizer P.toField_localizer_ne_zero) := by
  unfold PatchData.centerSet
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, patchDataOf, Finset.mem_toList, Set.Finite.mem_toFinset]

theorem patchDataOf_center_span (P : S.PatchParameters) : _root_.Desingularization.LogRegularModels.spanIn (localizedChart P.embed_ne_zero P.localizer) (patchDataOf P).centerSet =
    _root_.Desingularization.LogRegularModels.spanIn (localizedChart P.embed_ne_zero P.localizer) (insert (S.tCoordinate ^ S.innerBound) (toField P.embed_ne_zero '' (P.firstIdeal : Set (S.DilatationPolynomialRing P.polynomial)))) := by
  rw [patchDataOf_centerSet]
  exact span_insert_congr _ (centerGenerators_spec P.embed_ne_zero P.firstIdeal P.localizer P.toField_localizer_ne_zero).2.2

theorem patchDataOf_blowupChart (P : S.PatchParameters) : (patchDataOf P).blowupChart = idealBlowupChart P.embed_ne_zero P.firstIdeal P.localizer := by
  unfold PatchData.blowupChart
  have hb : (patchDataOf P).baseChart = localizedChart P.embed_ne_zero P.localizer := rfl
  rw [hb]
  unfold idealBlowupChart
  exact blowupChart_congr (patchDataOf_center_span P)

theorem patchDataOf_leftFactor_span (P : S.PatchParameters) : _root_.Desingularization.LogRegularModels.spanIn (idealBlowupChart P.embed_ne_zero P.firstIdeal P.localizer) (patchDataOf P).leftFactorSet =
    _root_.Desingularization.LogRegularModels.spanIn (idealBlowupChart P.embed_ne_zero P.firstIdeal P.localizer) (blowupRingToField P.embed_ne_zero P.firstIdeal P.localizer P.toField_localizer_ne_zero '' (P.leftIdeal : Set (S.normalizedChart P.polynomial P.firstIdeal P.localizer))) := by
  have hfit := P.ideals_property
  unfold JetSetup.IsFittingIdealPair at hfit
  exact span_generatorList P.embed_ne_zero P.firstIdeal P.localizer P.toField_localizer_ne_zero P.exponent P.leftIdeal hfit.1

theorem patchDataOf_rightFactor_span (P : S.PatchParameters) : _root_.Desingularization.LogRegularModels.spanIn (idealBlowupChart P.embed_ne_zero P.firstIdeal P.localizer) (patchDataOf P).rightFactorSet =
    _root_.Desingularization.LogRegularModels.spanIn (idealBlowupChart P.embed_ne_zero P.firstIdeal P.localizer) (blowupRingToField P.embed_ne_zero P.firstIdeal P.localizer P.toField_localizer_ne_zero '' (P.rightIdeal : Set (S.normalizedChart P.polynomial P.firstIdeal P.localizer))) := by
  have hfit := P.ideals_property
  unfold JetSetup.IsFittingIdealPair at hfit
  exact span_generatorList P.embed_ne_zero P.firstIdeal P.localizer P.toField_localizer_ne_zero P.exponent P.rightIdeal hfit.2.1

theorem patchDataOf_wellFormed (P : S.PatchParameters) : (patchDataOf P).WellFormed := by
  unfold PatchData.WellFormed
  have hbc : (patchDataOf P).blowupChart = idealBlowupChart P.embed_ne_zero P.firstIdeal P.localizer := patchDataOf_blowupChart P
  refine ⟨embed_mem_base P.polynomial, P.embed_ne_zero, toField_mem_away P.embed_ne_zero P.localizer, P.toField_localizer_ne_zero, List.cons_ne_nil _ _, ?_, ?_, ?_⟩
  · intro x hx
    have hx' : x ∈ centerGenerators P.embed_ne_zero P.firstIdeal P.localizer P.toField_localizer_ne_zero := by
      simpa [patchDataOf] using hx
    obtain ⟨z, -, rfl⟩ := (centerGenerators_spec P.embed_ne_zero P.firstIdeal P.localizer P.toField_localizer_ne_zero).1 hx'
    exact toField_mem_localizedChart P.embed_ne_zero P.localizer z
  · intro x hx
    have hx' : x ∈ generatorList P.embed_ne_zero P.firstIdeal P.localizer P.toField_localizer_ne_zero P.exponent P.leftIdeal := hx
    rw [hbc]
    exact generatorList_mem hx'
  · intro x hx
    have hx' : x ∈ generatorList P.embed_ne_zero P.firstIdeal P.localizer P.toField_localizer_ne_zero P.exponent P.rightIdeal := hx
    rw [hbc]
    exact generatorList_mem hx'

theorem patchDataOf_centerSet_subset (P : S.PatchParameters) : (patchDataOf P).centerSet ⊆ localizedChart P.embed_ne_zero P.localizer := by
  rw [patchDataOf_centerSet]
  exact (Set.insert_subset_insert (centerGenerators_spec P.embed_ne_zero P.firstIdeal P.localizer P.toField_localizer_ne_zero).1).trans
    (insert_parameter_pow_image_subset P.embed_ne_zero P.firstIdeal P.localizer)

theorem compatible_parameterPatch_self : (S.parameterPatch).Compatible S.parameterPatch := by
  unfold PatchData.Compatible
  exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem parameterPatch_center_span {R : Subalgebra k S.AmbientFunctionField} (hR : R ∈ _root_.Desingularization.LogRegularModels.spec (S.parameterPatch).baseChart) : _root_.Desingularization.LogRegularModels.spanIn R (S.parameterPatch).centerSet = (R : Set S.AmbientFunctionField) := by
  have hN := isUnitIn_pow (isUnitIn_parameter_of_mem_spec_baseChart hR) S.innerBound
  have hc : (S.parameterPatch).centerSet = {S.tCoordinate ^ S.innerBound} := by
    unfold PatchData.centerSet
    ext x
    simp [parameterPatch]
  rw [hc]
  exact span_eq_of_unit_mem (Set.singleton_subset_iff.2 (mem_of_isUnitIn hN)) (Set.mem_singleton _) hN

theorem parameterPatch_leftFactor_span {R : Subalgebra k S.AmbientFunctionField} : _root_.Desingularization.LogRegularModels.spanIn R (S.parameterPatch).leftFactorSet = (R : Set S.AmbientFunctionField) := by
  have hc : (S.parameterPatch).leftFactorSet = {1} := by
    unfold PatchData.leftFactorSet
    ext x
    simp [parameterPatch]
  rw [hc]
  exact span_eq_of_unit_mem (Set.singleton_subset_iff.2 R.one_mem) (Set.mem_singleton _) (isUnitIn_one R)

theorem parameterPatch_rightFactor_span {R : Subalgebra k S.AmbientFunctionField} : _root_.Desingularization.LogRegularModels.spanIn R (S.parameterPatch).rightFactorSet = (R : Set S.AmbientFunctionField) := by
  have hc : (S.parameterPatch).rightFactorSet = {1} := by
    unfold PatchData.rightFactorSet
    ext x
    simp [parameterPatch]
  rw [hc]
  exact span_eq_of_unit_mem (Set.singleton_subset_iff.2 R.one_mem) (Set.mem_singleton _) (isUnitIn_one R)

theorem compatible_parameterPatch_patchDataOf (P : S.PatchParameters) : (S.parameterPatch).Compatible (patchDataOf P) := by
  unfold PatchData.Compatible
  refine ⟨fun R hR hR' => ?_, fun R hR hR' => ?_, fun R hR hR' => ?_⟩
  · rw [parameterPatch_center_span hR]
    have hle : localizedChart P.embed_ne_zero P.localizer ≤ R := le_of_mem_spec hR'
    have hu := isUnitIn_pow (isUnitIn_parameter_of_mem_spec_baseChart hR) S.innerBound
    have hmem : S.tCoordinate ^ S.innerBound ∈ (patchDataOf P).centerSet := by
      rw [patchDataOf_centerSet]
      exact Set.mem_insert _ _
    exact (span_eq_of_unit_mem (fun x hx => hle (patchDataOf_centerSet_subset P hx)) hmem hu).symm
  · rw [parameterPatch_leftFactor_span]
    have hle : (patchDataOf P).blowupChart ≤ R := le_of_mem_spec hR'
    have hu := isUnitIn_pow (isUnitIn_parameter_of_mem_spec_blowupChart hR) P.exponent
    have hmem : S.tCoordinate ^ P.exponent ∈ (patchDataOf P).leftFactorSet := by
      change _ ∈ generatorList P.embed_ne_zero P.firstIdeal P.localizer P.toField_localizer_ne_zero P.exponent P.leftIdeal
      rw [mem_generatorList]
      exact Or.inl rfl
    refine (span_eq_of_unit_mem (fun x hx => hle ?_) hmem hu).symm
    have hx' : x ∈ generatorList P.embed_ne_zero P.firstIdeal P.localizer P.toField_localizer_ne_zero P.exponent P.leftIdeal := hx
    rw [patchDataOf_blowupChart]
    exact (generatorList_mem hx').1
  · rw [parameterPatch_rightFactor_span]
    have hle : (patchDataOf P).blowupChart ≤ R := le_of_mem_spec hR'
    have hu := isUnitIn_pow (isUnitIn_parameter_of_mem_spec_blowupChart hR) P.exponent
    have hmem : S.tCoordinate ^ P.exponent ∈ (patchDataOf P).rightFactorSet := by
      change _ ∈ generatorList P.embed_ne_zero P.firstIdeal P.localizer P.toField_localizer_ne_zero P.exponent P.rightIdeal
      rw [mem_generatorList]
      exact Or.inl rfl
    refine (span_eq_of_unit_mem (fun x hx => hle ?_) hmem hu).symm
    have hx' : x ∈ generatorList P.embed_ne_zero P.firstIdeal P.localizer P.toField_localizer_ne_zero P.exponent P.rightIdeal := hx
    rw [patchDataOf_blowupChart]
    exact (generatorList_mem hx').1

theorem _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.PatchData.Compatible.symm {r r' : S.PatchData} (h : r.Compatible r') : r'.Compatible r := by
  unfold PatchData.Compatible at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨fun R hR hR' => (h1 R hR' hR).symm, fun R hR hR' => (h2 R hR' hR).symm, fun R hR hR' => (h3 R hR' hR).symm⟩

set_option maxHeartbeats 4000000 in
theorem compatible_patchDataOf (T6 : S.TubeCover) (hL62 : S.SmoothChartsExist) (hGA : S.CenterSpansAgree) (hGJ : S.FactorSpansAgree) (P P' : S.PatchParameters) :
    (patchDataOf P).Compatible (patchDataOf P') := by
  unfold PatchData.Compatible
  refine ⟨fun R hR hR' => ?_, fun R hR hR' => ?_, fun R hR hR' => ?_⟩
  · have hle : localizedChart P.embed_ne_zero P.localizer ≤ R := le_of_mem_spec hR
    have hle' : localizedChart P'.embed_ne_zero P'.localizer ≤ R := le_of_mem_spec hR'
    rw [span_eq_of_le hle (patchDataOf_center_span P), span_eq_of_le hle' (patchDataOf_center_span P'),
      span_insert_parameter_pow_image P.embed_ne_zero P.firstIdeal P.parameter_pow_mem_first_ideal R,
      span_insert_parameter_pow_image P'.embed_ne_zero P'.firstIdeal P'.parameter_pow_mem_first_ideal R]
    exact hGA hL62 P.polynomial P'.polynomial P.embed_ne_zero P'.embed_ne_zero P.polynomial_mem P'.polynomial_mem
      P.firstIdeal P.secondIdeal P'.firstIdeal P'.secondIdeal P.parameter_pow_mem_first_ideal P'.parameter_pow_mem_first_ideal
      P.blowup_chart_characterization P'.blowup_chart_characterization P.localizer P.localizer_mem_second_ideal
      P'.localizer P'.localizer_mem_second_ideal P.toField_localizer_ne_zero P'.toField_localizer_ne_zero R hR hR'
  · rw [patchDataOf_blowupChart P] at hR
    rw [patchDataOf_blowupChart P'] at hR'
    rw [span_eq_of_le (le_of_mem_spec hR) (patchDataOf_leftFactor_span P), span_eq_of_le (le_of_mem_spec hR') (patchDataOf_leftFactor_span P')]
    exact (hGJ T6 hL62 P.polynomial P'.polynomial P.embed_ne_zero P'.embed_ne_zero P.polynomial_mem P'.polynomial_mem
      P.chartMap P'.chartMap P.chart_map_spec P'.chart_map_spec P.firstIdeal P.secondIdeal P'.firstIdeal P'.secondIdeal
      P.parameter_pow_mem_first_ideal P'.parameter_pow_mem_first_ideal P.blowup_chart_characterization P'.blowup_chart_characterization
      P.localizer P.localizer_mem_second_ideal P'.localizer P'.localizer_mem_second_ideal P.toField_localizer_ne_zero P'.toField_localizer_ne_zero
      P.exponent P'.exponent P.leftIdeal P.rightIdeal P'.leftIdeal P'.rightIdeal P.ideals_property P'.ideals_property R hR hR').1
  · rw [patchDataOf_blowupChart P] at hR
    rw [patchDataOf_blowupChart P'] at hR'
    rw [span_eq_of_le (le_of_mem_spec hR) (patchDataOf_rightFactor_span P), span_eq_of_le (le_of_mem_spec hR') (patchDataOf_rightFactor_span P')]
    exact (hGJ T6 hL62 P.polynomial P'.polynomial P.embed_ne_zero P'.embed_ne_zero P.polynomial_mem P'.polynomial_mem
      P.chartMap P'.chartMap P.chart_map_spec P'.chart_map_spec P.firstIdeal P.secondIdeal P'.firstIdeal P'.secondIdeal
      P.parameter_pow_mem_first_ideal P'.parameter_pow_mem_first_ideal P.blowup_chart_characterization P'.blowup_chart_characterization
      P.localizer P.localizer_mem_second_ideal P'.localizer P'.localizer_mem_second_ideal P.toField_localizer_ne_zero P'.toField_localizer_ne_zero
      P.exponent P'.exponent P.leftIdeal P.rightIdeal P'.leftIdeal P'.rightIdeal P.ideals_property P'.ideals_property R hR hR').2

end

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
