import Desingularization.FunctorialResolution.JetTubes.JetSetup.PatchAtlas.StandardPatches
import Desingularization.FunctorialResolution.JetTubes.JetSetup.TubeChart.TubeCovers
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

section

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem span_subset_span_of_le {A R : Subalgebra k K} (hAR : A ≤ R) {X Y : Set K} (h : X ⊆ _root_.Desingularization.LogRegularModels.spanIn A Y) :
    _root_.Desingularization.LogRegularModels.spanIn R X ⊆ _root_.Desingularization.LogRegularModels.spanIn R Y := by
  have hXR : X ⊆ _root_.Desingularization.LogRegularModels.spanIn R Y := by
    intro x hx
    have hxA : x ∈ Submodule.span A Y := h hx
    clear hx
    show x ∈ Submodule.span R Y
    induction hxA using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span hy
    | zero => exact Submodule.zero_mem _
    | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
    | smul a b _ hb =>
      have : (⟨(a : K), hAR a.2⟩ : R) • b ∈ Submodule.span R Y := Submodule.smul_mem _ _ hb
      simpa [Subalgebra.smul_def] using this
  exact Submodule.span_le.mpr hXR

theorem subset_span_of_span_eq {A : Subalgebra k K} {X Y : Set K} (h : _root_.Desingularization.LogRegularModels.spanIn A X = _root_.Desingularization.LogRegularModels.spanIn A Y) : X ⊆ _root_.Desingularization.LogRegularModels.spanIn A Y := by
  intro x hx
  have hx' : x ∈ _root_.Desingularization.LogRegularModels.spanIn A X := Submodule.subset_span hx
  rw [h] at hx'
  exact hx'

theorem span_eq_of_le {A R : Subalgebra k K} (hAR : A ≤ R) {X Y : Set K} (h : _root_.Desingularization.LogRegularModels.spanIn A X = _root_.Desingularization.LogRegularModels.spanIn A Y) :
    _root_.Desingularization.LogRegularModels.spanIn R X = _root_.Desingularization.LogRegularModels.spanIn R Y := by
  exact Set.Subset.antisymm (span_subset_span_of_le hAR (subset_span_of_span_eq h))
    (span_subset_span_of_le hAR (subset_span_of_span_eq h.symm))

theorem span_eq_of_unit_mem {R : Subalgebra k K} {X : Set K} (hX : X ⊆ R) {u : K} (hu : u ∈ X) (hU : _root_.Desingularization.LogRegularModels.IsUnitIn R u) :
    _root_.Desingularization.LogRegularModels.spanIn R X = (R : Set K) := by
  apply Set.Subset.antisymm
  · intro x hx
    have hx' : x ∈ Submodule.span R X := hx
    clear hx
    induction hx' using Submodule.span_induction with
    | mem y hy => exact hX hy
    | zero => exact R.zero_mem
    | add a b _ _ ha hb => exact R.add_mem ha hb
    | smul a b _ hb =>
      rw [Subalgebra.smul_def, smul_eq_mul]
      exact R.mul_mem a.2 hb
  · intro r hr
    have hmem : (⟨r * u⁻¹, R.mul_mem hr hU.2.2⟩ : R) • u ∈ Submodule.span R X :=
      Submodule.smul_mem _ _ (Submodule.subset_span hu)
    rw [Subalgebra.smul_def, smul_eq_mul] at hmem
    simp only [inv_mul_cancel_right₀ hU.2.1] at hmem
    exact hmem

theorem adjoin_div_le_of_subset_span {A : Subalgebra k K} {X Y : Set K} {s : K} (h : X ⊆ _root_.Desingularization.LogRegularModels.spanIn A Y) :
    Algebra.adjoin k ((A : Set K) ∪ (fun f => f / s) '' X) ≤ Algebra.adjoin k ((A : Set K) ∪ (fun f => f / s) '' Y) := by
  apply Algebra.adjoin_le
  rintro z (hz | ⟨x, hx, rfl⟩)
  · exact Algebra.subset_adjoin (Or.inl hz)
  · have hxA : x ∈ Submodule.span A Y := h hx
    clear hx
    induction hxA using Submodule.span_induction with
    | mem y hy => exact Algebra.subset_adjoin (Or.inr ⟨y, hy, rfl⟩)
    | zero => simp
    | add a b _ _ ha hb =>
      simp only [add_div]
      exact Subalgebra.add_mem _ ha hb
    | smul a b _ hb =>
      show (a • b) / s ∈ _
      rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]
      exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl a.2)) hb

theorem blowupChart_congr {A : Subalgebra k K} {X Y : Set K} {s : K} (h : _root_.Desingularization.LogRegularModels.spanIn A X = _root_.Desingularization.LogRegularModels.spanIn A Y) :
    Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A X s = Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A Y s := by
  unfold Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart
  rw [le_antisymm (adjoin_div_le_of_subset_span (subset_span_of_span_eq h))
    (adjoin_div_le_of_subset_span (subset_span_of_span_eq h.symm))]

end

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

def CenterSpansAgree : Prop :=
  S.SmoothChartsExist → ∀ (h h' : MvPolynomial (Fin S.L) k) (hh : S.baseEmbedding h ≠ 0) (hh' : S.baseEmbedding h' ≠ 0), h ∈ S.quotientIdealA → h' ∈ S.quotientIdealA →
    ∀ (𝔞 𝔟 : Ideal (S.DilatationPolynomialRing h)) (𝔞' 𝔟' : Ideal (S.DilatationPolynomialRing h')), S.chartParameter h ^ S.innerBound ∈ 𝔞 → S.chartParameter h' ^ S.innerBound ∈ 𝔞' →
    (∀ φ, S.IsCoordinateCompatible h φ → S.BlowupChartCharacterizesFrameLocus h φ 𝔞 𝔟) → (∀ φ', S.IsCoordinateCompatible h' φ' → S.BlowupChartCharacterizesFrameLocus h' φ' 𝔞' 𝔟') →
    ∀ b ∈ 𝔟, ∀ b' ∈ 𝔟', toField hh b ≠ 0 → toField hh' b' ≠ 0 →
    ∀ R, R ∈ _root_.Desingularization.LogRegularModels.spec (localizedChart hh b) → R ∈ _root_.Desingularization.LogRegularModels.spec (localizedChart hh' b') →
      _root_.Desingularization.LogRegularModels.spanIn R (toField hh '' (𝔞 : Set (S.DilatationPolynomialRing h))) = _root_.Desingularization.LogRegularModels.spanIn R (toField hh' '' (𝔞' : Set (S.DilatationPolynomialRing h')))

def FactorSpansAgree : Prop :=
  S.TubeCover → S.SmoothChartsExist → ∀ (h h' : MvPolynomial (Fin S.L) k) (hh : S.baseEmbedding h ≠ 0) (hh' : S.baseEmbedding h' ≠ 0), h ∈ S.quotientIdealA → h' ∈ S.quotientIdealA →
    ∀ (φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))
      (φ' : S.DilatationPolynomialRing h' →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h'))), S.IsCoordinateCompatible h φ → S.IsCoordinateCompatible h' φ' →
    ∀ (𝔞 𝔟 : Ideal (S.DilatationPolynomialRing h)) (𝔞' 𝔟' : Ideal (S.DilatationPolynomialRing h')), S.chartParameter h ^ S.innerBound ∈ 𝔞 → S.chartParameter h' ^ S.innerBound ∈ 𝔞' →
    (∀ φ, S.IsCoordinateCompatible h φ → S.BlowupChartCharacterizesFrameLocus h φ 𝔞 𝔟) → (∀ φ', S.IsCoordinateCompatible h' φ' → S.BlowupChartCharacterizesFrameLocus h' φ' 𝔞' 𝔟') →
    ∀ b ∈ 𝔟, ∀ b' ∈ 𝔟', ∀ (hb : toField hh b ≠ 0) (hb' : toField hh' b' ≠ 0) (n n' : ℕ) (jj nf : Ideal (S.normalizedChart h 𝔞 b))
      (jj' nf' : Ideal (S.normalizedChart h' 𝔞' b')), S.IsFittingIdealPair h φ 𝔞 b n jj nf → S.IsFittingIdealPair h' φ' 𝔞' b' n' jj' nf' →
    ∀ R, R ∈ _root_.Desingularization.LogRegularModels.spec (idealBlowupChart hh 𝔞 b) → R ∈ _root_.Desingularization.LogRegularModels.spec (idealBlowupChart hh' 𝔞' b') →
      _root_.Desingularization.LogRegularModels.spanIn R (blowupRingToField hh 𝔞 b hb '' (jj : Set _)) = _root_.Desingularization.LogRegularModels.spanIn R (blowupRingToField hh' 𝔞' b' hb' '' (jj' : Set _)) ∧
      _root_.Desingularization.LogRegularModels.spanIn R (blowupRingToField hh 𝔞 b hb '' (nf : Set _)) = _root_.Desingularization.LogRegularModels.spanIn R (blowupRingToField hh' 𝔞' b' hb' '' (nf' : Set _))

def ToFieldInjective : Prop := ∀ (h : MvPolynomial (Fin S.L) k) (hh : S.baseEmbedding h ≠ 0), Function.Injective (toField hh)

def BlowupRingEmbeds : Prop :=
  ∀ (h : MvPolynomial (Fin S.L) k) (hh : S.baseEmbedding h ≠ 0) (𝔞 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h) (hb : toField hh b ≠ 0),
    Function.Injective (blowupRingToField hh 𝔞 b hb) ∧ Set.range (blowupRingToField hh 𝔞 b hb) = (idealBlowupChart hh 𝔞 b : Set S.AmbientFunctionField)

structure PatchParameters where
  polynomial : MvPolynomial (Fin S.L) k
  embed_ne_zero : S.baseEmbedding polynomial ≠ 0
  chartMap : S.DilatationPolynomialRing polynomial →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl polynomial))
  firstIdeal : Ideal (S.DilatationPolynomialRing polynomial)
  secondIdeal : Ideal (S.DilatationPolynomialRing polynomial)
  localizer : S.DilatationPolynomialRing polynomial
  toField_localizer_ne_zero : toField embed_ne_zero localizer ≠ 0
  exponent : ℕ
  leftIdeal : Ideal (S.normalizedChart polynomial firstIdeal localizer)
  rightIdeal : Ideal (S.normalizedChart polynomial firstIdeal localizer)
  polynomial_mem : polynomial ∈ S.quotientIdealA
  chart_map_spec : S.IsCoordinateCompatible polynomial chartMap
  parameter_pow_mem_first_ideal : S.chartParameter polynomial ^ S.innerBound ∈ firstIdeal
  blowup_chart_characterization : ∀ φ', S.IsCoordinateCompatible polynomial φ' → S.BlowupChartCharacterizesFrameLocus polynomial φ' firstIdeal secondIdeal
  localizer_mem_second_ideal : localizer ∈ secondIdeal
  ideals_property : S.IsFittingIdealPair polynomial chartMap firstIdeal localizer exponent leftIdeal rightIdeal

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
