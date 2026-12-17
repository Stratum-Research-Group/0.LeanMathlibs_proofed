import Desingularization.WeakFactorization.WallCharts.FromData.WeightSpacesInChartSpans
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.WallCharts.FromData
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates Desingularization.WeakFactorization Desingularization.WeakFactorization.WallCharts
universe u
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]
variable {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {F : GradedExtension k K L} {Wd : Wall F Y I} {R0 : Subalgebra k K}

theorem span_subset_span {M : Type u} [Field M] [Algebra k M] {R : Subalgebra k M} {S T : Set M}
    (h : S ⊆ _root_.Desingularization.LogRegularModels.spanIn R T) : _root_.Desingularization.LogRegularModels.spanIn R S ⊆ _root_.Desingularization.LogRegularModels.spanIn R T := Submodule.span_le.2 h

theorem embedding_cancel (F : GradedExtension k K L) {l : ℤ} {g g' : K} (h : F.embedding g * F.gradingElement ^ l = F.embedding g' * F.gradingElement ^ l) : g = g' := by
  have hμ := Desingularization.SemistableReduction.BallFamilies.WeightGrading.ne_zero_of_transcendental F.embedding F.gradingElement F.transcendental
  exact F.embedding.toRingHom.injective (mul_right_cancel₀ (zpow_ne_zero l hμ) h)

theorem exists_mem_span_of_mem_span (o : OrbitPoint F Wd R0) {l : ℤ} {S : Set K} {X : Set L}
    (hX : ∀ x ∈ X, ∃ y ∈ S, x = F.embedding y * F.gradingElement ^ l) {x : L} (hx : x ∈ Submodule.span (Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.weightZeroSubalgebra F.embedding o.localAlgebra) X) :
    ∃ g ∈ _root_.Desingularization.LogRegularModels.spanIn R0 S, x = F.embedding g * F.gradingElement ^ l := by
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨y, hy, rfl⟩ := hX x hx; exact ⟨y, Submodule.subset_span hy, rfl⟩
  | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨g, hg, rfl⟩ := hx; obtain ⟨g', hg', rfl⟩ := hy
    exact ⟨g + g', Submodule.add_mem _ hg hg', by rw [map_add]; ring⟩
  | smul c x _ hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    obtain ⟨r, hr, hc⟩ := exists_eq_embedding_of_mem_invariants o c.2
    refine ⟨r * g, ?_, ?_⟩
    · have := Submodule.smul_mem (Submodule.span R0 S) (⟨r, hr⟩ : R0) hg
      rwa [Subalgebra.smul_def] at this
    · rw [Subalgebra.smul_def, hc, map_mul]; ring

theorem mem_walls (o : OrbitPoint F Wd R0) : R0 ∈ Wd.space := by
  obtain ⟨-, -, -, hWa, -, -⟩ := Wd.cover
  rw [hWa]; exact Set.mem_biUnion o.chartAlgebra_mem_charts o.base_mem_spec

variable [Desingularization.PerfectBaseField k] {o : OrbitPoint F Wd R0} (cd : OrbitChartData F Wd R0 o)

omit [Desingularization.PerfectBaseField k] in
theorem embedding_monomial_eq (m : Fin cd.numCoords → ℤ) : F.embedding (cd.chart.monomial m) * F.gradingElement ^ chartWeight cd m = generatorMonomial cd.coordGenerators m :=
  chartOfWeights_monomial F cd.weights cd.coordGenerators cd.hasWeight_coordGenerators R0 cd.numBoundaryCoords cd.numNonunitCoords cd.numBoundaryCoords_le cd.numNonunitCoords_le m

theorem chart_le_of_mem_spec {A' : Subalgebra k L} (hA' : A' ∈ Wd.charts) (hR0' : R0 ∈ _root_.Desingularization.LogRegularModels.spec (F.degreeZero A')) : A' ≤ o.localAlgebra := by
  have hb := base_field_axioms k
  obtain ⟨-, -, hBa, -, -, hsat⟩ := Wd.cover
  have hRB : o.localAlgebra ∈ Wd.base := by rw [hBa]; exact Set.mem_biUnion o.chartAlgebra_mem_charts o.localAlgebra_mem_spec
  have hq : F.degreeZero A' ≤ F.degreeZero o.localAlgebra := by
    show F.degreeZero A' ≤ o.localAlgebra.comap F.embedding
    rw [o.comap_localAlgebra]; exact (hb.spec_iff.1 hR0').2.1
  exact (hb.spec_iff.1 (hsat A' hA' o.localAlgebra hRB hq)).2.1

theorem wall_ideal_eq_span (l : ℤ) : weightIdeal F Wd.charts l R0 = _root_.Desingularization.LogRegularModels.spanIn R0 (cd.chart.monomial '' {m | m ∈ cd.chart.exponentCone ∧ cd.chart.weight m = l}) := by
  apply Set.Subset.antisymm
  · apply span_subset_span
    rintro g ⟨A', hA', hR0', hadj⟩
    have hle : Algebra.adjoin k ((F.embedding '' (R0 : Set K)) ∪ (A' : Set L)) ≤ o.localAlgebra := by
      rw [Algebra.adjoin_le_iff]
      rintro x (⟨r, hr, rfl⟩ | hx)
      · exact embedding_mem o hr
      · exact chart_le_of_mem_spec (o := o) hA' hR0' hx
    have hV : F.embedding g * F.gradingElement ^ l ∈ Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates.weightSubmodule F.embedding F.gradingElement o.localAlgebra l := ⟨hle hadj, g, rfl⟩
    have hN := weight_space_le_chartSpan cd l hV
    obtain ⟨g', hg', e⟩ := exists_mem_span_of_mem_span o (l := l) (S := cd.chart.monomial '' {m | m ∈ cd.chart.exponentCone ∧ cd.chart.weight m = l})
      (fun x hx => by
        obtain ⟨m, hm, hmw, rfl⟩ := hx
        have e := embedding_monomial_eq cd m
        rw [show chartWeight cd m = l from hmw] at e
        exact ⟨cd.chart.monomial m, ⟨m, ⟨hm, hmw⟩, rfl⟩, e.symm⟩) hN
    rw [embedding_cancel F e]; exact hg'
  · apply span_subset_span
    rintro _ ⟨m, ⟨hm, hmw⟩, rfl⟩
    apply Submodule.subset_span
    refine ⟨o.chartAlgebra, o.chartAlgebra_mem_charts, o.base_mem_spec, ?_⟩
    have e : F.embedding (cd.chart.monomial m) * F.gradingElement ^ l = generatorMonomial cd.coordGenerators m := by
      have := embedding_monomial_eq cd m; rw [show chartWeight cd m = l from hmw] at this; exact this
    rw [e]
    have hw : Desingularization.SemistableReduction.BallFamilies.HasMuWeight F.embedding F.gradingElement l (generatorMonomial cd.coordGenerators m : L) := by rw [← show chartWeight cd m = l from hmw]; exact unit_monomial_weight cd m
    obtain ⟨u, hu, a, haA, -, he⟩ := o.exists_eq_unit_mul_of_hasWeight (unit_monomial_mem cd m hm) hw
    rw [he]
    exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl ⟨u, hu.1, rfl⟩)) (Algebra.subset_adjoin (Or.inr haA))

theorem exists_positive_exponent_of_weight (l : ℤ) : ∃ m ∈ positiveExponents cd, chartWeight cd m = l := by
  obtain ⟨f, hf, hf0⟩ := Wd.weightIdeal_ne_zero l R0 (mem_walls o)
  rw [wall_ideal_eq_span cd l] at hf
  by_contra hc
  push Not at hc
  have he : cd.chart.monomial '' {m | m ∈ cd.chart.exponentCone ∧ cd.chart.weight m = l} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.2
    rintro _ ⟨m, ⟨hm, hmw⟩, rfl⟩
    exact hc m hm hmw
  rw [he] at hf
  have : f ∈ (⊥ : Submodule R0 K) := by rw [← Submodule.span_empty]; exact hf
  exact hf0 ((Submodule.mem_bot R0).1 this)

theorem chartWeight_compatible : cd.chart.WeightsAdmissible := by
  refine ⟨fun j h1 h2 => (cd.weight_not_mem_unitWeights j h1 h2).1, ?_, fun j h1 h2 m hm => (cd.weight_not_mem_unitWeights j h1 h2).2 m hm, cd.numCoords_le_succ, cd.weights_ne_zero_of_le⟩
  obtain ⟨m, -, hm⟩ := exists_positive_exponent_of_weight cd 1
  exact ⟨m, hm⟩

end Desingularization.WeakFactorization.WallCharts.FromData
