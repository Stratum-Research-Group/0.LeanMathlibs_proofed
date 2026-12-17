import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ChartGenerators
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.HorizontalChartPresentation
import Desingularization.SemistableReduction.FamilyLocalUniformization.LogChartAlgebra.GoodLocusProperties
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

theorem goodOnHorizontalChartOfPresentation_of_constantsEtaleOverLine (hLine : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ConstantsEtaleOverLine.{u}) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.GoodOnHorizontalChartOfPresentation.{u} := by
  classical
  intro kk _ _ g K _ _ L B c d ys Ws hB Sg Ys S Y hSg hS hY1 hY2 hgen H R hR
  have hB0 := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties kk
  obtain ⟨πs, hπs⟩ := L.base g.π (L.le g.π_mem)
  have hπc : πs⁻¹ ∈ L.familyConstants := L.inv_mem_constants ⟨g.π, L.le g.π_mem, hπs⟩
  have hπi : L.incl πs⁻¹ = (algebraMap g.Eb K g.π)⁻¹ := by rw [map_inv₀, hπs]
  have hpc : L.formUniformizer ∈ L.familyConstants := ⟨L.ϖ, L.mem, L.embedding_formUniformizer_eq_uniformizer⟩
  obtain ⟨x, C₁, hfg, hC, hSgC, hfr, hx, h, het⟩ := hLine kk g K L (Sg ∪ {L.formUniformizer, L.formUniformizer⁻¹, πs⁻¹}) (by
    intro z hz
    rcases Finset.mem_union.1 hz with hz | hz
    · exact hSg z hz
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact hpc
      · exact L.inv_mem_constants hpc
      · exact hπc)
  have hp : L.formUniformizer ∈ C₁ := hSgC _ (Finset.mem_union_right _ (by simp))
  have hpi : L.formUniformizer⁻¹ ∈ C₁ := hSgC _ (Finset.mem_union_right _ (by simp))
  have hπC : πs⁻¹ ∈ C₁ := hSgC _ (Finset.mem_union_right _ (by simp))
  have hIKinj := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coordinateEval_injective L ys Ws C₁ hC hB.ind
  have hIinj : Function.Injective (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coordinateEvalCodRestrict L ys Ws C₁ hC) := fun p q hpq => hIKinj (congrArg Subtype.val hpq)
  have hSr : S ⊆ Set.range (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coordinateEvalCodRestrict L ys Ws C₁ hC) := by
    intro p hp'
    have hle : Subring.closure (L.incl '' ((Sg : Set L.formField) ∪ Set.range ys ∪ Set.range Ws)) ≤ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coordinateEval L ys Ws C₁).range := by
      rw [Subring.closure_le]
      rintro _ ⟨w, ((hw | ⟨i, rfl⟩) | ⟨i, rfl⟩), rfl⟩
      · exact ⟨MvPolynomial.C ⟨w, hSgC w (Finset.mem_union_left _ hw)⟩, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coordinateEval_C L ys Ws C₁ _⟩
      · exact ⟨MvPolynomial.X (Sum.inl i), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coordinateEval_X L ys Ws C₁ _⟩
      · exact ⟨MvPolynomial.X (Sum.inr i), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coordinateEval_X L ys Ws C₁ _⟩
    obtain ⟨q, hq⟩ := hle (hS p hp')
    exact ⟨q, Subtype.ext hq⟩
  obtain ⟨B', _, t', φ, ht', hφt, hφinj, hYφ, hφcl⟩ := H _ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coordinateEvalCodRestrict L ys Ws C₁ hC) hIinj hSr
  set φK : B' →+* K := B.val.toRingHom.comp φ with hφK
  have hφKinj : Function.Injective φK := Subtype.val_injective.comp hφinj
  have hφKt : φK.comp t' = Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coordinateEval L ys Ws C₁ := by
    refine RingHom.ext fun p => ?_
    have := congrArg (fun f : MvPolynomial (Fin c ⊕ Fin d) C₁ →+* B => ((f p : B) : K)) hφt
    exact this
  have hsub : Algebra.adjoin kk ((C₁ : Set L.formField) ∪ Set.range ys ∪ Set.range Ws) ≤ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.adjoinCoordinates C₁ ys Ws Ys :=
    Algebra.adjoin_mono Set.subset_union_left
  have hrange : ∀ z : K, z ∈ Set.range φK ↔ ∃ a ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.adjoinCoordinates C₁ ys Ws Ys, L.incl a = z := by
    intro z
    constructor
    · rintro ⟨w, rfl⟩
      have key : ∀ b : B, b ∈ Subring.closure (Set.range ((Subalgebra.inclusion hB.le).toRingHom.comp (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coordinateEvalCodRestrict L ys Ws C₁ hC)) ∪ Y) →
          ∃ a ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.adjoinCoordinates C₁ ys Ws Ys, L.incl a = (b : K) := by
        intro b hb
        induction hb using Subring.closure_induction with
        | mem v hv =>
          rcases hv with ⟨p, rfl⟩ | hv
          · obtain ⟨a, ha, ha'⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_range_coordinateEval_iff L ys Ws C₁ _).1 ⟨p, rfl⟩
            exact ⟨a, hsub ha, ha'⟩
          · obtain ⟨z, hz, hzv⟩ := hY1 v hv
            exact ⟨z, Algebra.subset_adjoin (Or.inr hz), hzv⟩
        | zero => exact ⟨0, zero_mem _, by simp⟩
        | one => exact ⟨1, one_mem _, by simp⟩
        | add a b _ _ ha hb =>
          obtain ⟨a', ha', ha''⟩ := ha
          obtain ⟨b', hb', hb''⟩ := hb
          exact ⟨a' + b', add_mem ha' hb', by rw [map_add, ha'', hb'']; rfl⟩
        | neg a _ ha =>
          obtain ⟨a', ha', ha''⟩ := ha
          exact ⟨-a', neg_mem ha', by rw [map_neg, ha'']; rfl⟩
        | mul a b _ _ ha hb =>
          obtain ⟨a', ha', ha''⟩ := ha
          obtain ⟨b', hb', hb''⟩ := hb
          exact ⟨a' * b', mul_mem ha' hb', by rw [map_mul, ha'', hb'']; rfl⟩
      exact key _ (hφcl w)
    · rintro ⟨a, ha, rfl⟩
      have hbase : ∀ v ∈ Algebra.adjoin kk ((C₁ : Set L.formField) ∪ Set.range ys ∪ Set.range Ws), L.incl v ∈ Set.range φK := by
        intro v hv
        obtain ⟨p, hp'⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_range_coordinateEval_iff L ys Ws C₁ _).2 ⟨v, hv, rfl⟩
        exact ⟨t' p, by rw [← hp', ← hφKt]; rfl⟩
      induction ha using Algebra.adjoin_induction with
      | mem v hv =>
        rcases hv with hv | hv
        · exact hbase v (Algebra.subset_adjoin hv)
        · obtain ⟨b, hb, hbv⟩ := hY2 v hv
          obtain ⟨w, hw⟩ := hYφ b hb
          exact ⟨w, by rw [← hbv, ← hw]; rfl⟩
      | algebraMap r => exact hbase _ (Subalgebra.algebraMap_mem _ r)
      | add a b _ _ ha hb =>
        obtain ⟨p, hp'⟩ := ha
        obtain ⟨q, hq⟩ := hb
        exact ⟨p + q, by rw [map_add, map_add, hp', hq]⟩
      | mul a b _ _ ha hb =>
        obtain ⟨p, hp'⟩ := ha
        obtain ⟨q, hq⟩ := hb
        exact ⟨p * q, by rw [map_mul, map_mul, hp', hq]⟩
  have hBgen := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.eq_adjoin_chartGenerators L ys Ws hB.le πs⁻¹ hπi Ys Y hY1 hY2 hgen
  have hch : Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L B := by rw [hBgen]; exact (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.adjoin_finset_chart_definedOver kk g K L _).1
  have hdn : L.comapSubalgebra B = Algebra.adjoin kk (L.subfieldIntegers ∪ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.chartGenerators L ys Ws πs⁻¹ Ys : Set L.formField)) := by
    conv_lhs => rw [hBgen]
    exact (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.adjoin_finset_chart_definedOver kk g K L _).2
  have hloc : ∀ w ∈ L.comapSubalgebra B, ∃ a ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.adjoinCoordinates C₁ ys Ws Ys, ∃ f ∈ C₁, f ≠ 0 ∧ w = a / f := by
    intro w hw
    rw [hdn] at hw
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_eq_div_of_mem_adjoin_chartGenerators L ys Ws C₁ hfr πs⁻¹ hπC Ys hw
  have hCA : C₁ ≤ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.adjoinCoordinates C₁ ys Ws Ys := fun z hz => Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl hz)))
  have hcstB : ∀ z ∈ L.familyConstants, z ∈ L.comapSubalgebra B := by
    rintro z ⟨e, -, hze⟩
    show L.incl z ∈ B
    rw [hze]
    exact hB.le (Algebra.subset_adjoin (Or.inl (Or.inl ⟨e, rfl⟩)))
  have hAB : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.adjoinCoordinates C₁ ys Ws Ys ≤ L.comapSubalgebra B := by
    refine Algebra.adjoin_le ?_
    rintro w (((hw | ⟨i, rfl⟩) | ⟨i, rfl⟩) | hw)
    · exact hcstB w (hC w hw)
    · exact hB.le (Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩)))
    · exact hB.le (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))
    · obtain ⟨b, -, hb⟩ := hY2 w hw
      show L.incl w ∈ B
      rw [← hb]; exact b.2
  have hfrac : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.adjoinCoordinates C₁ ys Ws Ys) := by
    intro v
    obtain ⟨α, hα, β, hβ, hβ0, rfl⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_eq_div_comapSubalgebra L hch hB.ch.2.1 v
    obtain ⟨a, ha, f, hf, hf0, rfl⟩ := hloc α hα
    obtain ⟨b, hb, f', hf', hf'0, rfl⟩ := hloc β hβ
    have hb0 : b ≠ 0 := by rintro rfl; simp at hβ0
    refine ⟨a * f', mul_mem ha (hCA hf'), b * f, mul_mem hb (hCA hf), mul_ne_zero hb0 hf0, ?_⟩
    field_simp
  have hlc := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isEtaleLogChart_adjoinCoordinates L ys Ws C₁ hC hfg x hx h het Ys hB.ind t' ht' φK hφKinj hφKt hrange hfrac hp hpi (fun i => i.elim0)
  obtain ⟨p, hpp, rfl⟩ := hR
  have hS₁ : L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt B p) ∈ Desingularization.LogRegularModels.spec (L.comapSubalgebra B) := ⟨_, Ideal.comap_isPrime _ _, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.comapSubalgebra_localizationAt_eq_localizationAt_comap L hch hpp⟩
  have hS₂ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.mem_spec_of_mem_spec_localization L hCA hAB (fun f hf => hcstB _ (L.inv_mem_constants (hC f hf))) hloc hS₁
  obtain ⟨C', -⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.LogCharts.LogChartProperties.logChartPointHasLogCoord kk L.formField L.uniformizerIdeal _ _ _ _ _ _ _ _ _ hlc _ hS₂
  exact ⟨C'⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
