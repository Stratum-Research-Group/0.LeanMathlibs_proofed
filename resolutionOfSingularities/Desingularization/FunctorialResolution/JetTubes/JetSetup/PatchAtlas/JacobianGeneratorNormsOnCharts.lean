import Desingularization.FunctorialResolution.JetTubes.JetSetup.ChartPointEstimates
import Desingularization.FunctorialResolution.JetTubes.JetSetup.PatchAtlas.ActionRelationOfCoordinates
import Desingularization.FunctorialResolution.JetTubes.JetSetup.PatchAtlas.JacobianGeneratorsOnCovers
import Desingularization.FunctorialResolution.JetTubes.JetSetup.PatchAtlas.CoactionOnBlowupCharts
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

namespace HahnSeriesPoints

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {κ : Type u} [Field κ] [Algebra k κ]

private theorem bddAbove_norm_image {B : Type u} [CommRing B] [Algebra k B] (θ : B →ₐ[k] HahnRing κ) (G : Set B) :
    BddAbove ((fun g : B => hahnNorm (θ g)) '' G) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨g, -, rfl⟩
  exact HahnNorm.hahnNorm_le_one _

private theorem norm_le_sSup_of_mem_span {B : Subalgebra k K} (θ : B →ₐ[k] HahnRing κ) {G : Set K} {x : B}
    (hx : x ∈ Ideal.span {g : B | (g : K) ∈ G}) :
    hahnNorm (θ x) ≤ sSup ((fun g : B => hahnNorm (θ g)) '' {g : B | (g : K) ∈ G}) := by
  have hbdd := bddAbove_norm_image θ {g : B | (g : K) ∈ G}
  have hnn : 0 ≤ sSup ((fun g : B => hahnNorm (θ g)) '' {g : B | (g : K) ∈ G}) := by
    apply Real.sSup_nonneg
    rintro _ ⟨g, -, rfl⟩
    exact HahnNorm.hahnNorm_nonneg _
  induction hx using Submodule.span_induction with
  | mem y hy => exact le_csSup hbdd ⟨y, hy, rfl⟩
  | zero => rw [map_zero, HahnNorm.hahnNorm_zero]; exact hnn
  | add y z _ _ hy hz =>
      rw [map_add]
      exact (HahnNorm.hahnNorm_add_le_max _ _).trans (max_le hy hz)
  | smul c y _ hy =>
      rw [smul_eq_mul, map_mul, HahnNorm.hahnNorm_mul]
      exact (mul_le_of_le_one_left (HahnNorm.hahnNorm_nonneg _) (HahnNorm.hahnNorm_le_one _)).trans hy

private theorem norm_le_sSup_of_spanIn_eq {B : Subalgebra k K} (θ : B →ₐ[k] HahnRing κ) {G G' : Set K} (hG : G ⊆ B)
    (he : _root_.Desingularization.LogRegularModels.spanIn B G' = _root_.Desingularization.LogRegularModels.spanIn B G) {x : B} (hx : (x : K) ∈ G') :
    hahnNorm (θ x) ≤ sSup ((fun g : B => hahnNorm (θ g)) '' {g : B | (g : K) ∈ G}) := by
  have hxK : (x : K) ∈ Submodule.span B G := by
    have h' : (x : K) ∈ _root_.Desingularization.LogRegularModels.spanIn B G' := Submodule.subset_span hx
    rw [he] at h'
    exact h'
  have key : ∀ z ∈ Submodule.span B G, ∃ y ∈ Ideal.span {g : B | (g : K) ∈ G}, (y : K) = z := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz => exact ⟨⟨z, hG hz⟩, Ideal.subset_span hz, rfl⟩
    | zero => exact ⟨0, zero_mem _, rfl⟩
    | add z₁ z₂ _ _ h₁ h₂ =>
        obtain ⟨y₁, hy₁, e₁⟩ := h₁
        obtain ⟨y₂, hy₂, e₂⟩ := h₂
        exact ⟨y₁ + y₂, add_mem hy₁ hy₂, by rw [Subalgebra.coe_add, e₁, e₂]⟩
    | smul c z _ hz =>
        obtain ⟨y, hy, e⟩ := hz
        exact ⟨c * y, Ideal.mul_mem_left _ c hy, by rw [Subalgebra.coe_mul, e, Subalgebra.smul_def, smul_eq_mul]⟩
  obtain ⟨y, hy, e⟩ := key _ hxK
  obtain rfl : y = x := Subtype.ext e
  exact norm_le_sSup_of_mem_span θ hy

def NormImageBddAbove : Prop :=
  ∀ {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ] {B : Type u} [CommRing B] [Algebra k B]
    (θ : B →ₐ[k] HahnRing κ) (G : Set B), BddAbove ((fun g : B => hahnNorm (θ g)) '' G)

theorem norm_image_bddAbove_all : NormImageBddAbove.{u} := by
  intro k _ κ _ _ B _ _ θ G
  exact bddAbove_norm_image θ G

def NormLeSupOfSpan : Prop :=
  ∀ {k K : Type u} [Field k] [Field K] [Algebra k K] {κ : Type u} [Field κ] [Algebra k κ]
    {B : Subalgebra k K} (θ : B →ₐ[k] HahnRing κ) {G G' : Set K} (_hG : G ⊆ B)
    (_he : _root_.Desingularization.LogRegularModels.spanIn B G' = _root_.Desingularization.LogRegularModels.spanIn B G) {x : B} (_hx : (x : K) ∈ G'),
    hahnNorm (θ x) ≤ sSup ((fun g : B => hahnNorm (θ g)) '' {g : B | (g : K) ∈ G})

theorem norm_le_sSup_of_spanIn_eq_all : NormLeSupOfSpan.{u} := by
  intro k K _ _ _ κ _ _ B θ G G' hG he x hx
  exact norm_le_sSup_of_spanIn_eq θ hG he hx

end HahnSeriesPoints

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

private theorem IsStandardPatch.span_j_generators_eq (hP : D.IsStandardPatch a h hh φ 𝔞 𝔟 b hb n jj nf) :
    _root_.Desingularization.LogRegularModels.spanIn (D.blowupChart a) (D.fittingSet a) = _root_.Desingularization.LogRegularModels.spanIn (D.blowupChart a) (blowupRingToField hh 𝔞 b hb '' (jj : Set (S.normalizedChart h 𝔞 b))) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hspan, -⟩ := hP
  exact hspan

private theorem image_j_ideal_subset_patchRing (hP : D.IsStandardPatch a h hh φ 𝔞 𝔟 b hb n jj nf) :
    blowupRingToField hh 𝔞 b hb '' (jj : Set (S.normalizedChart h 𝔞 b)) ⊆ D.blowupChart a := by
  rintro _ ⟨z, -, rfl⟩
  exact (toBlowupChart hP z).2

private theorem le_norm_j_generators (hP : D.IsStandardPatch a h hh φ 𝔞 𝔟 b hb n jj nf) (w : D.blowupChart a →ₐ[k] HahnRing κ)
    (h0 : w ⟨S.tCoordinate, mem_patchRing_T a⟩ ≠ 0) (h1 : hahnNorm (w ⟨S.tCoordinate, mem_patchRing_T a⟩) < 1) (x : D.blowupChart a) (hx : (x : S.AmbientFunctionField) ∈ D.fittingSet a) :
    hahnNorm (w x) ≤ supNorm (blowupChartPoint hP w h0 h1) (jj : Set (S.normalizedChart h 𝔞 b)) := by
  refine (HahnSeriesPoints.norm_le_sSup_of_spanIn_eq w (image_j_ideal_subset_patchRing hP)
    (IsStandardPatch.span_j_generators_eq hP) hx).trans (le_of_eq ?_)
  unfold supNorm
  congr 1
  ext r
  constructor
  · rintro ⟨g, ⟨z, hz, hzg⟩, rfl⟩
    refine ⟨z, hz, ?_⟩
    have hg : toBlowupChart hP z = g := Subtype.ext hzg
    subst hg
    rfl
  · rintro ⟨z, hz, rfl⟩
    exact ⟨toBlowupChart hP z, ⟨z, hz, rfl⟩, rfl⟩

private theorem norm_j_generators_le (hP : D.IsStandardPatch a h hh φ 𝔞 𝔟 b hb n jj nf) (hjS : D.fittingSet a ⊆ D.blowupChart a) (w : D.blowupChart a →ₐ[k] HahnRing κ)
    (h0 : w ⟨S.tCoordinate, mem_patchRing_T a⟩ ≠ 0) (h1 : hahnNorm (w ⟨S.tCoordinate, mem_patchRing_T a⟩) < 1) :
    supNorm (blowupChartPoint hP w h0 h1) (jj : Set (S.normalizedChart h 𝔞 b)) ≤
      sSup ((fun g : D.blowupChart a => hahnNorm (w g)) '' {g : D.blowupChart a | (g : S.AmbientFunctionField) ∈ D.fittingSet a}) := by
  unfold supNorm
  apply Real.sSup_le
  · rintro _ ⟨z, hz, rfl⟩
    exact HahnSeriesPoints.norm_le_sSup_of_spanIn_eq w hjS (IsStandardPatch.span_j_generators_eq hP).symm
      (x := toBlowupChart hP z) ⟨z, hz, rfl⟩
  · apply Real.sSup_nonneg
    rintro _ ⟨g, -, rfl⟩
    exact HahnNorm.hahnNorm_nonneg _

end

def LeNormJGenerators : Prop :=
  ∀ {a : Fin D.numPatches} {h : MvPolynomial (Fin S.L) k} {hh : S.baseEmbedding h ≠ 0}
    {φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))} {𝔞 𝔟 : Ideal (S.DilatationPolynomialRing h)}
    {b : S.DilatationPolynomialRing h} {hb : toField hh b ≠ 0} {n : ℕ} {jj nf : Ideal (S.normalizedChart h 𝔞 b)}
    {κ : Type u} [Field κ] [Algebra k κ]
    (hP : D.IsStandardPatch a h hh φ 𝔞 𝔟 b hb n jj nf) (w : D.blowupChart a →ₐ[k] HahnRing κ)
    (h0 : w ⟨S.tCoordinate, mem_patchRing_T a⟩ ≠ 0) (h1 : hahnNorm (w ⟨S.tCoordinate, mem_patchRing_T a⟩) < 1) (x : D.blowupChart a)
    (_hx : (x : S.AmbientFunctionField) ∈ D.fittingSet a),
    hahnNorm (w x) ≤ supNorm (blowupChartPoint hP w h0 h1) (jj : Set (S.normalizedChart h 𝔞 b))

theorem le_norm_j_generators_all : D.LeNormJGenerators := by
  intro a h hh φ 𝔞 𝔟 b hb n jj nf κ _ _ hP w h0 h1 x hx
  exact le_norm_j_generators hP w h0 h1 x hx

def NormJGeneratorsLe : Prop :=
  ∀ {a : Fin D.numPatches} {h : MvPolynomial (Fin S.L) k} {hh : S.baseEmbedding h ≠ 0}
    {φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))} {𝔞 𝔟 : Ideal (S.DilatationPolynomialRing h)}
    {b : S.DilatationPolynomialRing h} {hb : toField hh b ≠ 0} {n : ℕ} {jj nf : Ideal (S.normalizedChart h 𝔞 b)}
    {κ : Type u} [Field κ] [Algebra k κ]
    (hP : D.IsStandardPatch a h hh φ 𝔞 𝔟 b hb n jj nf) (_hjS : D.fittingSet a ⊆ D.blowupChart a) (w : D.blowupChart a →ₐ[k] HahnRing κ)
    (h0 : w ⟨S.tCoordinate, mem_patchRing_T a⟩ ≠ 0) (h1 : hahnNorm (w ⟨S.tCoordinate, mem_patchRing_T a⟩) < 1),
    supNorm (blowupChartPoint hP w h0 h1) (jj : Set (S.normalizedChart h 𝔞 b)) ≤
      sSup ((fun g : D.blowupChart a => hahnNorm (w g)) '' {g : D.blowupChart a | (g : S.AmbientFunctionField) ∈ D.fittingSet a})

theorem norm_j_generators_le_all : D.NormJGeneratorsLe := by
  intro a h hh φ 𝔞 𝔟 b hb n jj nf κ _ _ hP hjS w h0 h1
  exact norm_j_generators_le hP hjS w h0 h1

theorem j_generators_subset_patchRing (hD : D.IsAdmissible) (a : Fin D.numPatches) : D.fittingSet a ⊆ D.blowupChart a := by
  intro x hx
  obtain ⟨j, rfl⟩ := hx
  exact hD.fittingGenerator_mem a j

private theorem j_generators_nonempty (hD : D.IsAdmissible) (a : Fin D.numPatches) : ({g : D.blowupChart a | (g : S.AmbientFunctionField) ∈ D.fittingSet a} : Set (D.blowupChart a)).Nonempty := by
  refine ⟨⟨D.fittingGenerator a ⟨0, hD.numFittingGenerators_pos a⟩, hD.fittingGenerator_mem a _⟩, ?_⟩
  show _ ∈ Set.range (D.fittingGenerator a)
  exact Set.mem_range_self _

variable (hρ : IsRepresentation S.ρ)

private theorem sup_norm_j_generators_le_normSup {a a' : Fin D.numPatches} (hD : D.IsAdmissible) {κ : Type u} [Field κ] [Algebra k κ]
    (y : comparisonRing hρ D a a' →ₐ[k] HahnRing κ) :
    sSup ((fun g : D.blowupChart a => hahnNorm ((y.comp (blowupChartToLocalizedGroupRing a (S.coaction hρ (D.patchDenominator a')))) g)) '' {g : D.blowupChart a | (g : S.AmbientFunctionField) ∈ D.fittingSet a}) ≤
      setNorm y {x : comparisonRing hρ D a a' | ∃ s ∈ D.fittingSet a, (x : S.GroupFunctionField) = algebraMap S.AmbientFunctionField S.GroupFunctionField s} := by
  unfold setNorm
  apply csSup_le_csSup (HahnSeriesPoints.bddAbove_norm_image y _)
  · exact (j_generators_nonempty hD a).image _
  · rintro _ ⟨g, hg, rfl⟩
    exact ⟨blowupChartToLocalizedGroupRing a (S.coaction hρ (D.patchDenominator a')) g, ⟨g, hg, rfl⟩, rfl⟩

private theorem sup_norm_j_generators_le_normSup_of_action {a a' : Fin D.numPatches} (hD : D.IsAdmissible)
    (hα : ∀ z ∈ D.blowupChart a', S.coaction hρ z ∈ comparisonRing hρ D a a') {κ : Type u} [Field κ] [Algebra k κ]
    (y : comparisonRing hρ D a a' →ₐ[k] HahnRing κ) :
    sSup ((fun g : D.blowupChart a' => hahnNorm ((y.comp (translatedBlowupChartMap hρ a a' (S.coaction hρ (D.patchDenominator a')) hα)) g)) ''
        {g : D.blowupChart a' | (g : S.AmbientFunctionField) ∈ D.fittingSet a'}) ≤
      setNorm y {x : comparisonRing hρ D a a' | ∃ s ∈ D.fittingSet a', (x : S.GroupFunctionField) = S.coaction hρ s} := by
  unfold setNorm
  apply csSup_le_csSup (HahnSeriesPoints.bddAbove_norm_image y _)
  · exact (j_generators_nonempty hD a').image _
  · rintro _ ⟨g, hg, rfl⟩
    exact ⟨translatedBlowupChartMap hρ a a' (S.coaction hρ (D.patchDenominator a')) hα g, ⟨g, hg, rfl⟩, rfl⟩

private theorem j_generators_norm_compatible_of_charts (hSL : SmoothLiftingModPow.{u}) (hL62 : S.SmoothChartsExist) (hL63b : S.NearbyFormalPointsTransport) (T6 : S.TubeCover)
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
    (∀ s ∈ D.fittingSet a', ∀ hs : S.coaction hρ s ∈ comparisonRing hρ D a a',
      hahnNorm (y ⟨_, hs⟩) ≤ setNorm y {x : comparisonRing hρ D a a' | ∃ s ∈ D.fittingSet a, (x : S.GroupFunctionField) = algebraMap S.AmbientFunctionField S.GroupFunctionField s}) ∧
    (∀ s ∈ D.fittingSet a, ∀ hs : algebraMap S.AmbientFunctionField S.GroupFunctionField s ∈ comparisonRing hρ D a a',
      hahnNorm (y ⟨_, hs⟩) ≤ setNorm y {x : comparisonRing hρ D a a' | ∃ s ∈ D.fittingSet a', (x : S.GroupFunctionField) = S.coaction hρ s}) := by
  have hα := coaction_blowupChart_mem_localized_blowupChart hρ hA0 hSA hD hF a a'
  let w₁ : D.blowupChart a →ₐ[k] HahnRing κ :=
    y.comp (blowupChartToLocalizedGroupRing a (S.coaction hρ (D.patchDenominator a')))
  let w₂ : D.blowupChart a' →ₐ[k] HahnRing κ :=
    y.comp (translatedBlowupChartMap hρ a a' (S.coaction hρ (D.patchDenominator a')) hα)
  have hT₁ : w₁ ⟨S.tCoordinate, mem_patchRing_T a⟩ = y (comparisonT hρ D a a') := rfl
  have hn₁ : hahnNorm (w₁ ⟨S.tCoordinate, mem_patchRing_T a⟩) = hahnNorm (y (comparisonT hρ D a a')) := by
    rw [hT₁]
  have hn₂ : hahnNorm (w₂ ⟨S.tCoordinate, mem_patchRing_T a'⟩) =
      hahnNorm (w₁ ⟨S.tCoordinate, mem_patchRing_T a⟩) :=
    (norm_action_T_eq hρ a a' _ hα y).2
  have h0₁ : w₁ ⟨S.tCoordinate, mem_patchRing_T a⟩ ≠ 0 := by
    intro h0
    have h00 : hahnNorm (w₁ ⟨S.tCoordinate, mem_patchRing_T a⟩) = 0 := by
      rw [h0, HahnNorm.hahnNorm_zero]
    rw [hn₁] at h00
    rw [h00] at hy0
    exact lt_irrefl _ hy0
  have h1₁ : hahnNorm (w₁ ⟨S.tCoordinate, mem_patchRing_T a⟩) < 1 := by
    rw [hn₁]; exact hy1
  have h0₂ : w₂ ⟨S.tCoordinate, mem_patchRing_T a'⟩ ≠ 0 := by
    intro h0
    have h00 : hahnNorm (w₂ ⟨S.tCoordinate, mem_patchRing_T a'⟩) = 0 := by
      rw [h0, HahnNorm.hahnNorm_zero]
    rw [hn₂, hn₁] at h00
    rw [h00] at hy0
    exact lt_irrefl _ hy0
  have h1₂ : hahnNorm (w₂ ⟨S.tCoordinate, mem_patchRing_T a'⟩) < 1 := by
    rw [hn₂, hn₁]; exact hy1
  obtain ⟨ξ₁, hu₁, hrel₁, ht₁, hc₁, hx₁⟩ := chart_points_lift (D := D) hSL hL62 hP hκ w₁
  obtain ⟨ξ₂, hu₂, hrel₂, ht₂, hc₂, hx₂⟩ := chart_points_lift (D := D) hSL hL62 hP' hκ w₂
  have hz₁ := blowupChartPoint_lies_over (D := D) hP w₁ h0₁ h1₁ ξ₁ hu₁ hrel₁
  have hz₂ := blowupChartPoint_lies_over (D := D) hP' w₂ h0₂ h1₂ ξ₂ hu₂ hrel₂
  obtain ⟨hT, hC, hX⟩ := action_relation_of_coords hρ a a' _ hα y ξ₁ ξ₂ ht₁ hc₁ hx₁ ht₂ hc₂ hx₂
  have heq := j_generators_norm_eq (S := S) hL63b T6 hκ hP.2.1 (hP.2.2.2.1 φ hP.2.1) hP.2.2.2.2.1
    hP.2.2.2.2.2.1 hP'.2.1 (hP'.2.2.2.1 φ' hP'.2.1) hP'.2.2.2.2.1 hP'.2.2.2.2.2.1
    (blowupChartPoint hP w₁ h0₁ h1₁) (blowupChartPoint hP' w₂ h0₂ h1₂) ξ₁ ξ₂ hu₁ hu₂ hz₁ hz₂
    _ _ _ _ _ hT hC hX
  have hsub₁ := j_generators_subset_patchRing hD a
  have hsub₂ := j_generators_subset_patchRing hD a'
  have hA := norm_j_generators_le hP hsub₁ w₁ h0₁ h1₁
  have hB := norm_j_generators_le hP' hsub₂ w₂ h0₂ h1₂
  have hA' := sup_norm_j_generators_le_normSup hρ (a := a) (a' := a') hD y
  have hB' := sup_norm_j_generators_le_normSup_of_action hρ hD hα y
  refine ⟨fun s hs hs' => ?_, fun s hs hs' => ?_⟩
  · calc hahnNorm (y ⟨_, hs'⟩) = hahnNorm (w₂ ⟨s, hsub₂ hs⟩) := rfl
      _ ≤ _ := le_norm_j_generators hP' w₂ h0₂ h1₂ ⟨s, hsub₂ hs⟩ hs
      _ = _ := heq
      _ ≤ _ := hA
      _ ≤ _ := hA'
  · calc hahnNorm (y ⟨_, hs'⟩) = hahnNorm (w₁ ⟨s, hsub₁ hs⟩) := rfl
      _ ≤ _ := le_norm_j_generators hP w₁ h0₁ h1₁ ⟨s, hsub₁ hs⟩ hs
      _ = _ := heq.symm
      _ ≤ _ := hB
      _ ≤ _ := hB'

private theorem j_generators_norm_compatible (hSL : SmoothLiftingModPow.{u}) (hL62 : S.SmoothChartsExist) (hL63b : S.NearbyFormalPointsTransport) (T6 : S.TubeCover)
    (hA0 : S.CoactionPreservesBaseAlgebra hρ) (hSA : S.CenterIdealCoactionStable hρ) (hD : D.IsAdmissible) (hF : D.AllPatchesStandardOrTrivial) {a a' : Fin D.numPatches}
    (ha : ¬ D.IsTrivialPatch a) (ha' : ¬ D.IsTrivialPatch a') : JGeneratorsNormCompatible hρ D a a' := by
  intro κ _ _ hκ y hy0 hy1
  obtain ⟨h, hh, φ, 𝔞, 𝔟, b, hb, n, jj, nf, hP⟩ := Or.resolve_left (hF a) ha
  obtain ⟨h', hh', φ', 𝔞', 𝔟', b', hb', n', jj', nf', hP'⟩ := Or.resolve_left (hF a') ha'
  exact j_generators_norm_compatible_of_charts hρ hSL hL62 hL63b T6 hA0 hSA hD hF hP hP' hκ y hy0 hy1

def JGeneratorsNormCompatibleAll : Prop :=
  ∀ (_hSL : SmoothLiftingModPow.{u}) (_hL62 : S.SmoothChartsExist) (_hL63b : S.NearbyFormalPointsTransport) (_T6 : S.TubeCover)
    (_hA0 : S.CoactionPreservesBaseAlgebra hρ) (_hSA : S.CenterIdealCoactionStable hρ) (_hD : D.IsAdmissible) (_hF : D.AllPatchesStandardOrTrivial) {a a' : Fin D.numPatches}
    (_ha : ¬ D.IsTrivialPatch a) (_ha' : ¬ D.IsTrivialPatch a'), JGeneratorsNormCompatible hρ D a a'

theorem j_generators_norm_compatible_all : D.JGeneratorsNormCompatibleAll hρ := by
  intro hSL hL62 hL63b T6 hA0 hSA hD hF a a' ha ha'
  exact j_generators_norm_compatible hρ hSL hL62 hL63b T6 hA0 hSA hD hF ha ha'

end PatchAtlas

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
