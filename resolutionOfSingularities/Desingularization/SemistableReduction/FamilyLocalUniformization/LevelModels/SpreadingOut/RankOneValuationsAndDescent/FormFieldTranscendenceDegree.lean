import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.NormalizationOfLevelForm
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.BareResidueField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.DimensionFormula
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem trdeg_formField_eq_trdeg_add_one [IsAlgClosed kk] {L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K} {A : Subalgebra g.vE.integer K} {A' : Subalgebra kk L.formField}
    (hA : ∀ x : K, IsIntegral A x → x ∈ A) (hc : Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L A) (h : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.IsChartSpread L A A') {N : ℕ} (hN : Algebra.trdeg kk L.formField = N)
    (hπ : (algebraMap g.Eb K L.ϖ)⁻¹ ∉ A) {n : ℕ} (hn : Algebra.trdeg g.Eb K = n) : N = n + 1 := by
  haveI := h.isNoetherianRing_normalizationOfLevelForm
  haveI := h.isIntegrallyClosed_normalizationOfLevelForm
  haveI := h.isFractionRing_normalizationOfLevelForm
  let t : L.familyNormalizationOfLevelForm A := ⟨L.formUniformizer, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.mem_normalizationOfLevelForm_of_mem_subfieldIntegers L A (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.formUniformizer_mem_subfieldIntegers L)⟩
  have ht0 : t ≠ 0 := fun e => L.formUniformizer_ne_zero_of_form (congrArg Subtype.val e)
  have htu : ¬ IsUnit t := fun hu => by
    have h1 : L.formUniformizer⁻¹ ∈ L.familyNormalizationOfLevelForm A := ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isUnit_iff_ne_zero_and_inv_mem (L.familyNormalizationOfLevelForm A) t).1 hu).2
    have h2 : IsIntegral (L.comapSubalgebra A) L.formUniformizer⁻¹ := Desingularization.SemistableReduction.BirationalAlgebra.NormalizationFinite.mem_normalize_iff_isIntegral.1 h1
    have h3 : IsIntegral A (L.incl L.formUniformizer⁻¹) := h2.map_of_comp_eq (L.comapSubalgebraHom A) L.incl (by ext y; rfl)
    have h4 := hA _ h3
    rw [map_inv₀, L.embedding_formUniformizer_eq_uniformizer] at h4
    exact hπ h4
  have hne : Ideal.span {t} ≠ ⊤ := by rwa [Ne, Ideal.span_singleton_eq_top]
  obtain ⟨q, hq⟩ := Ideal.nonempty_minimalPrimes hne
  have hqp : q.IsPrime := hq.1.1
  have hh : q.height = 1 := by
    apply le_antisymm (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {t}) q hq)
    rw [← Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero ht0) htu]
    exact Ideal.height_mono hq.1.2
  obtain ⟨w, d, -, hd, ⟨b, hb⟩, -⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EventuallyDvdUniformizerOfVertexValuations.exists_isVertexValuation_of_height_eq_one hc h hN q hqp hh (hq.1.2 (Ideal.mem_span_singleton_self t))
  have e := hb.lift_cardinalMk_eq_trdeg
  rw [hn] at e
  have e' : d = n := by simpa using e
  omega

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.DimensionFormula
