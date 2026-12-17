import Desingularization.FunctorialResolution.JetTubes.JetSetup.NormalGeneratorNorms
import Desingularization.FunctorialResolution.JetTubes.JetSetup.PatchAtlas.JacobianGeneratorNormsOnCharts
import Desingularization.FunctorialResolution.JetTubes.NormComparison.SupremumNorms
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

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.Functorial.StableCharts Desingularization.FunctorialResolution.JetTubes.CoefficientExtension

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] {S : JetSetup k A K Q q m}

namespace PatchAtlas

variable {D : S.PatchAtlas}

section

variable {a : Fin D.numPatches} {h : MvPolynomial (Fin S.L) k} {hh : S.baseEmbedding h ≠ 0}
  {φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))} {𝔞 𝔟 : Ideal (S.DilatationPolynomialRing h)}
  {b : S.DilatationPolynomialRing h} {hb : toField hh b ≠ 0} {n : ℕ} {jj nf : Ideal (S.normalizedChart h 𝔞 b)}
  {κ : Type u} [Field κ] [Algebra k κ]

theorem IsStandardPatch.span_n_generators_eq (hP : D.IsStandardPatch a h hh φ 𝔞 𝔟 b hb n jj nf) :
    _root_.Desingularization.LogRegularModels.spanIn (D.blowupChart a) (D.weightedFittingSet a) = _root_.Desingularization.LogRegularModels.spanIn (D.blowupChart a) (blowupRingToField hh 𝔞 b hb '' (nf : Set (S.normalizedChart h 𝔞 b))) := by
  exact hP.2.2.2.2.2.2.2.2.2.2.2.2

theorem image_n_ideal_subset_patchRing (hP : D.IsStandardPatch a h hh φ 𝔞 𝔟 b hb n jj nf) :
    blowupRingToField hh 𝔞 b hb '' (nf : Set (S.normalizedChart h 𝔞 b)) ⊆ D.blowupChart a := by
  rintro _ ⟨z, -, rfl⟩
  exact standardChartMap_mem_blowupChart hP z

theorem le_norm_n_generators (hP : D.IsStandardPatch a h hh φ 𝔞 𝔟 b hb n jj nf) (w : D.blowupChart a →ₐ[k] HahnRing κ)
    (h0 : w ⟨S.tCoordinate, mem_patchRing_T a⟩ ≠ 0) (h1 : hahnNorm (w ⟨S.tCoordinate, mem_patchRing_T a⟩) < 1) (x : D.blowupChart a)
    (hx : (x : S.AmbientFunctionField) ∈ D.weightedFittingSet a) :
    hahnNorm (w x) ≤ supNorm (blowupChartPoint hP w h0 h1) (nf : Set (S.normalizedChart h 𝔞 b)) := by
  refine (HahnSeriesPoints.norm_le_sSup_of_spanIn_eq_all w (image_n_ideal_subset_patchRing hP) hP.span_n_generators_eq hx).trans (le_of_eq ?_)
  unfold supNorm
  congr 1
  ext r
  constructor
  · rintro ⟨g, ⟨z, hz, hgz⟩, rfl⟩
    have hzg : toBlowupChart hP z = g := Subtype.ext hgz
    subst hzg
    exact ⟨z, hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨toBlowupChart hP z, ⟨z, hz, rfl⟩, rfl⟩

private theorem hahnNorm_nonneg {F : Type u} [Field F] (x : HahnRing F) : 0 ≤ hahnNorm x := by
  unfold hahnNorm
  split_ifs <;> positivity

private theorem ne_zero_of_hahnNorm_pos {F : Type u} [Field F] {x : HahnRing F} (hx : 0 < hahnNorm x) : x ≠ 0 := by
  rintro rfl
  simp [hahnNorm] at hx

theorem norm_n_generators_le (hP : D.IsStandardPatch a h hh φ 𝔞 𝔟 b hb n jj nf) (hnS : D.weightedFittingSet a ⊆ D.blowupChart a) (w : D.blowupChart a →ₐ[k] HahnRing κ)
    (h0 : w ⟨S.tCoordinate, mem_patchRing_T a⟩ ≠ 0) (h1 : hahnNorm (w ⟨S.tCoordinate, mem_patchRing_T a⟩) < 1) :
    supNorm (blowupChartPoint hP w h0 h1) (nf : Set (S.normalizedChart h 𝔞 b)) ≤
      sSup ((fun g : D.blowupChart a => hahnNorm (w g)) '' {g : D.blowupChart a | (g : S.AmbientFunctionField) ∈ D.weightedFittingSet a}) := by
  unfold supNorm
  apply Real.sSup_le
  · rintro _ ⟨z, hz, rfl⟩
    have hx : ((toBlowupChart hP z : D.blowupChart a) : S.AmbientFunctionField) ∈
        blowupRingToField hh 𝔞 b hb '' _ := Set.mem_image_of_mem _ hz
    exact HahnSeriesPoints.norm_le_sSup_of_spanIn_eq_all w hnS hP.span_n_generators_eq.symm hx
  · apply Real.sSup_nonneg
    rintro _ ⟨g, -, rfl⟩
    exact hahnNorm_nonneg _

end

theorem n_generators_subset_patchRing (hD : D.IsAdmissible) (a : Fin D.numPatches) : D.weightedFittingSet a ⊆ D.blowupChart a := by
  rintro _ ⟨e, rfl⟩
  exact hD.weightedFittingGenerator_mem a e

variable (hρ : IsRepresentation S.ρ)

theorem sup_norm_n_generators_le_normSup {a a' : Fin D.numPatches} {κ : Type u} [Field κ] [Algebra k κ] (y : comparisonRing hρ D a a' →ₐ[k] HahnRing κ) :
    sSup ((fun g : D.blowupChart a => hahnNorm ((y.comp (blowupChartToLocalizedGroupRing a (S.coaction hρ (D.patchDenominator a')))) g)) '' {g : D.blowupChart a | (g : S.AmbientFunctionField) ∈ D.weightedFittingSet a}) ≤
      setNorm y {x : comparisonRing hρ D a a' | ∃ s ∈ D.weightedFittingSet a, (x : S.GroupFunctionField) = algebraMap S.AmbientFunctionField S.GroupFunctionField s} := by
  unfold setNorm
  apply Real.sSup_le
  · rintro _ ⟨g, hg, rfl⟩
    apply le_csSup (HahnSeriesPoints.norm_image_bddAbove_all y _)
    exact ⟨blowupChartToLocalizedGroupRing a _ g, ⟨g, hg, rfl⟩, rfl⟩
  · apply Real.sSup_nonneg
    rintro _ ⟨x, -, rfl⟩
    exact hahnNorm_nonneg _

theorem sup_norm_n_generators_le_normSup_of_action {a a' : Fin D.numPatches} (hα : ∀ z ∈ D.blowupChart a', S.coaction hρ z ∈ comparisonRing hρ D a a') {κ : Type u} [Field κ]
    [Algebra k κ] (y : comparisonRing hρ D a a' →ₐ[k] HahnRing κ) :
    sSup ((fun g : D.blowupChart a' => hahnNorm ((y.comp (translatedBlowupChartMap hρ a a' (S.coaction hρ (D.patchDenominator a')) hα)) g)) ''
        {g : D.blowupChart a' | (g : S.AmbientFunctionField) ∈ D.weightedFittingSet a'}) ≤
      setNorm y {x : comparisonRing hρ D a a' | ∃ s ∈ D.weightedFittingSet a', (x : S.GroupFunctionField) = S.coaction hρ s} := by
  unfold setNorm
  apply Real.sSup_le
  · rintro _ ⟨g, hg, rfl⟩
    apply le_csSup (HahnSeriesPoints.norm_image_bddAbove_all y _)
    exact ⟨translatedBlowupChartMap hρ a a' _ hα g, ⟨g, hg, rfl⟩, rfl⟩
  · apply Real.sSup_nonneg
    rintro _ ⟨x, -, rfl⟩
    exact hahnNorm_nonneg _

theorem n_generators_norm_compatible_of_charts (hSL : SmoothLiftingModPow.{u}) (hL62 : S.SmoothChartsExist) (hL63b : S.NearbyFormalPointsTransport) (T6 : S.TubeCover)
    (hA0 : S.CoactionPreservesBaseAlgebra hρ) (hSA : S.CenterIdealCoactionStable hρ) (hD : D.IsAdmissible) (hF : D.AllPatchesStandardOrTrivial) {a a' : Fin D.numPatches}
    {h : MvPolynomial (Fin S.L) k} {hh : S.baseEmbedding h ≠ 0}
    {φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))} {𝔞 𝔟 : Ideal (S.DilatationPolynomialRing h)}
    {b : S.DilatationPolynomialRing h} {hb : toField hh b ≠ 0} {n : ℕ} {jj nf : Ideal (S.normalizedChart h 𝔞 b)}
    (hP : D.IsStandardPatch a h hh φ 𝔞 𝔟 b hb n jj nf)
    {h' : MvPolynomial (Fin S.L) k} {hh' : S.baseEmbedding h' ≠ 0}
    {φ' : S.DilatationPolynomialRing h' →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h'))} {𝔞' 𝔟' : Ideal (S.DilatationPolynomialRing h')}
    {b' : S.DilatationPolynomialRing h'} {hb' : toField hh' b' ≠ 0} {n' : ℕ} {jj' nf' : Ideal (S.normalizedChart h' 𝔞' b')}
    (hP' : D.IsStandardPatch a' h' hh' φ' 𝔞' 𝔟' b' hb' n' jj' nf')
    {κ : Type u} [Field κ] [Algebra k κ] (hκ : IsAlgClosed κ) (y : comparisonRing hρ D a a' →ₐ[k] HahnRing κ)
    (hy0 : 0 < hahnNorm (y (comparisonT hρ D a a'))) (hy1 : hahnNorm (y (comparisonT hρ D a a')) < 1) :
    (∀ s ∈ D.weightedFittingSet a', ∀ hs : S.coaction hρ s ∈ comparisonRing hρ D a a',
      hahnNorm (y ⟨_, hs⟩) ≤ setNorm y {x : comparisonRing hρ D a a' | ∃ s ∈ D.weightedFittingSet a, (x : S.GroupFunctionField) = algebraMap S.AmbientFunctionField S.GroupFunctionField s}) ∧
    (∀ s ∈ D.weightedFittingSet a, ∀ hs : algebraMap S.AmbientFunctionField S.GroupFunctionField s ∈ comparisonRing hρ D a a',
      hahnNorm (y ⟨_, hs⟩) ≤ setNorm y {x : comparisonRing hρ D a a' | ∃ s ∈ D.weightedFittingSet a', (x : S.GroupFunctionField) = S.coaction hρ s}) := by
  have hα : ∀ z ∈ D.blowupChart a', S.coaction hρ z ∈ comparisonRing hρ D a a' :=
    coaction_blowupChart_mem_localized_blowupChart hρ hA0 hSA hD hF a a'
  have hW : D.weightedFittingSet a ⊆ D.blowupChart a := n_generators_subset_patchRing hD a
  have hW' : D.weightedFittingSet a' ⊆ D.blowupChart a' := n_generators_subset_patchRing hD a'
  have hn := (norm_action_T_eq hρ a a' _ hα y).2
  have h0₁ : (y.comp (blowupChartToLocalizedGroupRing a (S.coaction hρ (D.patchDenominator a'))))
      ⟨S.tCoordinate, mem_patchRing_T a⟩ ≠ 0 := ne_zero_of_hahnNorm_pos hy0
  have h1₁ : hahnNorm ((y.comp (blowupChartToLocalizedGroupRing a (S.coaction hρ (D.patchDenominator a'))))
      ⟨S.tCoordinate, mem_patchRing_T a⟩) < 1 := hy1
  have h0₂ : (y.comp (translatedBlowupChartMap hρ a a' _ hα)) ⟨S.tCoordinate, mem_patchRing_T a'⟩ ≠ 0 :=
    ne_zero_of_hahnNorm_pos (by rw [AlgHom.comp_apply, hn]; exact hy0)
  have h1₂ : hahnNorm ((y.comp (translatedBlowupChartMap hρ a a' _ hα)) ⟨S.tCoordinate, mem_patchRing_T a'⟩) < 1 := by
    rw [AlgHom.comp_apply, hn]; exact hy1
  obtain ⟨ξ₁, hu₁, hc₁, ht₁, hl₁, hj₁⟩ :=
    chart_points_lift hSL hL62 hP hκ (y.comp (blowupChartToLocalizedGroupRing a (S.coaction hρ (D.patchDenominator a'))))
  obtain ⟨ξ₂, hu₂, hc₂, ht₂, hl₂, hj₂⟩ :=
    chart_points_lift hSL hL62 hP' hκ (y.comp (translatedBlowupChartMap hρ a a' _ hα))
  obtain ⟨r₁, r₂, r₃⟩ := action_relation_of_coords hρ a a' _ hα y ξ₁ ξ₂ ht₁ hl₁ hj₁ ht₂ hl₂ hj₂
  have hlo₁ := blowupChartPoint_lies_over hP _ h0₁ h1₁ ξ₁ hu₁ hc₁
  have hlo₂ := blowupChartPoint_lies_over hP' _ h0₂ h1₂ ξ₂ hu₂ hc₂
  have heq := n_generators_norm_eq hρ hL63b T6 hκ hP.2.1 (hP.2.2.2.1 φ hP.2.1) hP.2.2.2.2.1 hP.2.2.2.2.2.1
    hP'.2.1 (hP'.2.2.2.1 φ' hP'.2.1) hP'.2.2.2.2.1 hP'.2.2.2.2.2.1
    (blowupChartPoint hP _ h0₁ h1₁) (blowupChartPoint hP' _ h0₂ h1₂) ξ₁ ξ₂ hu₁ hu₂ hlo₁ hlo₂ _ _ _ _ _ r₁ r₂ r₃
  refine ⟨fun s hs hs' => ?_, fun s hs hs' => ?_⟩
  · have e : hahnNorm (y ⟨_, hs'⟩) = hahnNorm ((y.comp (translatedBlowupChartMap hρ a a' _ hα)) ⟨s, hW' hs⟩) := rfl
    exact e.trans_le (((le_norm_n_generators hP' _ h0₂ h1₂ _ hs).trans heq.le).trans
      ((norm_n_generators_le hP hW _ h0₁ h1₁).trans (sup_norm_n_generators_le_normSup hρ y)))
  · have e : hahnNorm (y ⟨_, hs'⟩) = hahnNorm ((y.comp (blowupChartToLocalizedGroupRing a
        (S.coaction hρ (D.patchDenominator a')))) ⟨s, hW hs⟩) := rfl
    exact e.trans_le (((le_norm_n_generators hP _ h0₁ h1₁ _ hs).trans heq.symm.le).trans
      ((norm_n_generators_le hP' hW' _ h0₂ h1₂).trans (sup_norm_n_generators_le_normSup_of_action hρ hα y)))

theorem n_generators_norm_compatible (hSL : SmoothLiftingModPow.{u}) (hL62 : S.SmoothChartsExist) (hL63b : S.NearbyFormalPointsTransport) (T6 : S.TubeCover)
    (hA0 : S.CoactionPreservesBaseAlgebra hρ) (hSA : S.CenterIdealCoactionStable hρ) (hD : D.IsAdmissible) (hF : D.AllPatchesStandardOrTrivial) {a a' : Fin D.numPatches}
    (ha : ¬ D.IsTrivialPatch a) (ha' : ¬ D.IsTrivialPatch a') : NGeneratorsNormCompatible hρ D a a' := by
  intro κ _ _ hκ y hy0 hy1
  obtain ⟨h, hh, φ, 𝔞, 𝔟, b, hb, n, jj, nf, hP⟩ := Or.resolve_left (hF a) ha
  obtain ⟨h', hh', φ', 𝔞', 𝔟', b', hb', n', jj', nf', hP'⟩ := Or.resolve_left (hF a') ha'
  exact n_generators_norm_compatible_of_charts hρ hSL hL62 hL63b T6 hA0 hSA hD hF hP hP' hκ y hy0 hy1

end PatchAtlas

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
