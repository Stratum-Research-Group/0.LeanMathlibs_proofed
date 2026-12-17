import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.HeightOneValuation
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.GaussNorm
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.HeightTranscendenceDegree
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ChartSpread
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ExtendedValuation
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations

variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem IsChartSpread.exists_eq_div_comapSubalgebra {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {A : Subalgebra g.vE.integer K} {A' : Subalgebra kk L.formField} (h : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.IsChartSpread L A A') :
    ∀ x : L.formField, ∃ a ∈ L.comapSubalgebra A, ∃ b ∈ L.comapSubalgebra A, b ≠ 0 ∧ x = a / b := fun x => by
  obtain ⟨a, ha, b, hb, hb0, e⟩ := h.fr x
  exact ⟨a, h.isLocalizationSubalgebra.le ha, b, h.isLocalizationSubalgebra.le hb, hb0, e⟩

theorem IsChartSpread.isNoetherianRing_normalizationOfLevelForm [IsAlgClosed kk] {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {A : Subalgebra g.vE.integer K} {A' : Subalgebra kk L.formField} (h : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.IsChartSpread L A A') :
    IsNoetherianRing (L.familyNormalizationOfLevelForm A) := by
  have hln : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.IsLocalizationSubalgebra (Desingularization.LogRegularModels.normalization A') (L.familyNormalizationOfLevelForm A) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.mapToNormalization (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.levelUnitsSubmonoid L A')) := h.isLocalizationSubalgebra.normalization
  have hch := (Desingularization.SemistableReduction.BirationalAlgebra.normalizationFinite kk h.fg h.fr).1
  letI := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.inclusionAlgebra hln.le
  haveI := hln.isLocalization
  haveI : Algebra.FiniteType kk (Desingularization.LogRegularModels.normalization A') := (Subalgebra.fg_iff_finiteType _).1 hch.1
  haveI : IsNoetherianRing (Desingularization.LogRegularModels.normalization A') := Algebra.FiniteType.isNoetherianRing kk _
  exact IsLocalization.isNoetherianRing (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.mapToNormalization (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.levelUnitsSubmonoid L A')) _ inferInstance

theorem IsChartSpread.isIntegrallyClosed_normalizationOfLevelForm {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {A : Subalgebra g.vE.integer K} {A' : Subalgebra kk L.formField} (h : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.IsChartSpread L A A') :
    IsIntegrallyClosed (L.familyNormalizationOfLevelForm A) := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.isIntegrallyClosed_normalization h.exists_eq_div_comapSubalgebra

theorem IsChartSpread.isFractionRing_normalizationOfLevelForm {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {A : Subalgebra g.vE.integer K} {A' : Subalgebra kk L.formField} (h : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.IsChartSpread L A A') :
    IsFractionRing (L.familyNormalizationOfLevelForm A) L.formField := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.isFractionRing_of_forall_eq_div fun x => by
  obtain ⟨a, ha, b, hb, hb0, e⟩ := h.exists_eq_div_comapSubalgebra x
  exact ⟨a, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.le_normalization _ ha, b, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.le_normalization _ hb, hb0, e⟩

theorem mem_normalizationOfLevelForm_of_mem_subfieldIntegers (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (A : Subalgebra g.vE.integer K) {y : L.formField} (hy : y ∈ L.subfieldIntegers) : y ∈ L.familyNormalizationOfLevelForm A :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.le_normalization _ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.mem_comapSubalgebra_of_mem_subfieldIntegers L A hy)

theorem exists_isVertexValuation_of_height_eq_one [IsAlgClosed kk] {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {A : Subalgebra g.vE.integer K} {A' : Subalgebra kk L.formField}
    (hc : Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L A) (h : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.IsChartSpread L A A') {N : ℕ} (hN : Algebra.trdeg kk L.formField = N)
    (q : Ideal (L.familyNormalizationOfLevelForm A)) (hq : q.IsPrime) (hh : q.height = 1)
    (hp : (⟨L.formUniformizer, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.mem_normalizationOfLevelForm_of_mem_subfieldIntegers L A (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.formUniformizer_mem_subfieldIntegers L)⟩ : L.familyNormalizationOfLevelForm A) ∈ q) :
    ∃ (w : Valuation K ℝ≥0) (d : ℕ), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.IsVertexValuation g A w ∧ d + 1 = N ∧ Desingularization.SemistableReduction.PositiveCharUniformization.HasTranscendenceBasisOfCard g.Eb K d ∧
      ∀ x : L.formField, w (L.incl x) ≤ 1 → ∃ a b : L.familyNormalizationOfLevelForm A, b ∉ q ∧ x * (b : L.formField) = (a : L.formField) := by
  classical
  have hl := h.isLocalizationSubalgebra
  have hln : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.IsLocalizationSubalgebra (Desingularization.LogRegularModels.normalization A') (L.familyNormalizationOfLevelForm A) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.mapToNormalization (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.levelUnitsSubmonoid L A')) := hl.normalization
  have hch := (Desingularization.SemistableReduction.BirationalAlgebra.normalizationFinite kk h.fg h.fr).1
  letI := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.inclusionAlgebra hln.le
  haveI := hln.isLocalization
  haveI := h.isNoetherianRing_normalizationOfLevelForm
  haveI := h.isIntegrallyClosed_normalizationOfLevelForm
  haveI := h.isFractionRing_normalizationOfLevelForm
  obtain ⟨v, hv1, hvq, hvp, hvx⟩ := Desingularization.SemistableReduction.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.exists_valuation_of_height_eq_one (F := L.formField) q hh ⟨L.formUniformizer, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.mem_normalizationOfLevelForm_of_mem_subfieldIntegers L A (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.formUniformizer_mem_subfieldIntegers L)⟩ hp
    (fun e => L.formUniformizer_ne_zero_of_form (congrArg Subtype.val e)) (g.vE L.ϖ) (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 L.ne)) L.lt
  have hvc := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.valuation_eq_of_embedding_eq_algebraMap L v (fun y hy => hv1 ⟨y, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.mem_normalizationOfLevelForm_of_mem_subfieldIntegers L A hy⟩) hvp
  obtain ⟨w, hwc, hwv⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.rankOneValuationExtends kk g K L v hvc
  have hq' : (q.under (Desingularization.LogRegularModels.normalization A')).IsPrime := inferInstance
  have hh' : (q.under (Desingularization.LogRegularModels.normalization A')).height = 1 := by
    rw [IsLocalization.height_under (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.mapToNormalization (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.levelUnitsSubmonoid L A')) q, hh]
  obtain ⟨h', d, e1, e2, e3⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.exists_height_add_trdeg_eq hch.1 hch.2.1 hN (q.under (Desingularization.LogRegularModels.normalization A')) hq'
  have hh1 : h' = 1 := by rw [hh'] at e1; exact_mod_cast e1.symm
  obtain ⟨W, hW⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.exists_aeval_notMem_of_isIntegral (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.le_normalization A') (fun b hb => Desingularization.SemistableReduction.BirationalAlgebra.NormalizationFinite.mem_normalize_iff_isIntegral.1 hb)
    (q.under (Desingularization.LogRegularModels.normalization A')) e2
  let W' : Fin d → L.formField := fun i => (W i : L.formField)
  have hcoe : ∀ Q : MvPolynomial (Fin d) kk, ((MvPolynomial.aeval W Q : A') : L.formField) = MvPolynomial.aeval W' Q :=
    fun Q => MvPolynomial.comp_aeval_apply (f := W) A'.val Q
  have hval : ∀ Q : MvPolynomial (Fin d) kk, Q ≠ 0 → v (MvPolynomial.aeval W' Q) = 1 := fun Q hQ => by
    have hn := hW Q hQ
    have hmem : MvPolynomial.aeval W' Q ∈ L.familyNormalizationOfLevelForm A := by
      rw [← hcoe]; exact hln.le (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.le_normalization A' (MvPolynomial.aeval W Q).2)
    have h2 : (⟨MvPolynomial.aeval W' Q, hmem⟩ : L.familyNormalizationOfLevelForm A) ∉ q := fun hc' => hn (by
      show algebraMap (Desingularization.LogRegularModels.normalization A') (L.familyNormalizationOfLevelForm A) _ ∈ q
      convert hc' using 1
      exact Subtype.ext (hcoe Q))
    exact le_antisymm (hv1 ⟨_, hmem⟩) (not_lt.1 fun hlt => h2 ((hvq ⟨_, hmem⟩).1 hlt))
  have hres : Desingularization.SemistableReduction.PositiveCharUniformization.IsResidueAlgIndependent g.vE w (L.incl ∘ W') := Desingularization.SemistableReduction.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.isResidueAlgIndependent_of_map_algebraMap w hwc _
    (fun i => by
      rw [Function.comp, hwv]; exact hv1 ⟨W' i, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.le_normalization _ (hl.le (W i).2)⟩)
    (fun Q hQ => by rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.aeval_embedding_comp_map, hwv]; exact hval Q hQ)
  have hind := Desingularization.SemistableReduction.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.algebraicIndependent_of_isResidueAlgIndependent w hwc _ hres
  have hbasis := Desingularization.SemistableReduction.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.isTranscendenceBasis_of_trdeg_le L W' hind (by rw [hN]; exact_mod_cast (by omega : N ≤ d + 1))
  refine ⟨w, d, ⟨hwc, ?_, d, L.incl ∘ W', ⟨_, hbasis⟩, fun i => hl.le (W i).2, hres⟩, by omega, ⟨_, hbasis⟩,
    fun x hx => ?_⟩
  · intro a ha
    rw [hc] at ha
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.valuation_le_one_of_mem_baseChangeSubalgebra L _ w hwc (fun x hx => by rw [hwv]; exact hv1 ⟨x, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.le_normalization _ hx⟩) a ha
  · rw [hwv] at hx; exact hvx x hx

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations
