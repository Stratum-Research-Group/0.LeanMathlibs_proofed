import Foliation.Curves.GlobalStep.InvariantIdealBlowupStatements
import Foliation.Curves.GlobalStep.GradedVarietyFactsOverPerfectField

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem spanIn_over_larger_of_spanIn {R R' : Subalgebra k K} (h : R ≤ R') (S : Set K) :
    spanIn R' (spanIn R S) = spanIn R' S := by
  apply Set.Subset.antisymm
  · intro x hx
    have hsub : spanIn R S ⊆ spanIn R' S := by
      intro y hy
      unfold spanIn at hy ⊢
      refine Submodule.span_induction (p := fun y _ => y ∈ (Submodule.span R' S : Set K)) ?_ ?_ ?_ ?_ hy
      · intro z hz; exact Submodule.subset_span hz
      · exact Submodule.zero_mem _
      · intro a b _ _ ha hb; exact Submodule.add_mem _ ha hb
      · intro r a _ ha
        have : r • a = (⟨(r : K), h r.2⟩ : R') • a := by
          rw [Subalgebra.smul_def, Subalgebra.smul_def]
        rw [this]; exact Submodule.smul_mem _ _ ha
    unfold spanIn at hx ⊢
    have : Submodule.span R' (spanIn R S) ≤ Submodule.span R' S := Submodule.span_le.2 hsub
    exact this hx
  · intro x hx
    unfold spanIn at hx ⊢
    exact Submodule.span_mono (Submodule.subset_span (R := R)) hx

theorem spanIn_one (R : Subalgebra k K) : spanIn R {1} = (R : Set K) := by
  ext x
  unfold spanIn
  simp only [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩; rw [Subalgebra.smul_def, smul_eq_mul, mul_one]; exact a.2
  · intro hx; exact ⟨⟨x, hx⟩, by rw [Subalgebra.smul_def, smul_eq_mul, mul_one]⟩

end

theorem closureIdealBlowupIsModel : ClosureIdealBlowupIsModel.{u} := by
  intro k K _ _ _ _ D X W V hX hW hVW c hc
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  obtain ⟨hXv, hπ, -, -⟩ := hX
  let F := GradedVarietyWithBoundary.ofVariety X hXv (nonGoodLocusIdeal D X) hπ
  have hps : ∀ R ∈ X, pullback X (nonGoodLocusIdeal D X) R = nonGoodLocusIdeal D X R := fun R hR => (ChartProperties.idealSheafAxioms k).pull_self hXv hπ hR
  obtain ⟨J, hJ, hJc, rfl, hprinc⟩ := hW
  have hFW : F.IsModel (normalizedBlowup X J) :=
    ⟨J, ⟨hJ, trivialGrading_isInvariantIdeal hJ, fun R hR => by rw [show F.space = X from rfl, show F.π = nonGoodLocusIdeal D X from rfl, hps R hR]; exact hJc R hR⟩, rfl⟩
  have hvar := (modelProperties k).isVariety_and_modif_of_isModel hFW
  have hWv : IsNormalVariety (normalizedBlowup X J) := hvar.1
  have hcbar : F.IsAdmissibleIdeal (normalizedBlowup X J) (extendByClosure V c) ∧ ∀ R ∈ V, extendByClosure V c R = c R := by
    rcases V.eq_empty_or_nonempty with hV | hV
    · subst hV
      have hI : IsCoherentIdeal (normalizedBlowup X J) (extendByClosure ∅ c) := by
        intro A _ _
        refine ⟨{1}, Set.finite_singleton 1, ?_, ⟨1, rfl, one_ne_zero⟩, ?_⟩
        · intro x hx; rw [Set.mem_singleton_iff.1 hx]; exact one_mem A
        · intro R _
          rw [spanIn_one]
          ext x; simp [extendByClosure]
      refine ⟨⟨hI, trivialGrading_isInvariantIdeal hI, ?_⟩, fun R hR => by simp at hR⟩
      intro R _ f hf
      have hfR : f ∈ R := by
        unfold pullback spanIn at hf
        refine Submodule.span_induction (p := fun y _ => y ∈ R) ?_ ?_ ?_ ?_ hf
        · rintro y ⟨R₀, -, hd, hy⟩; exact hd.1 hy.1
        · exact R.zero_mem
        · intro a b _ _ ha hb; exact R.add_mem ha hb
        · intro r a _ ha; rw [Subalgebra.smul_def]; exact R.mul_mem r.2 ha
      exact ⟨hfR, 1, by rw [pow_one]; unfold spanIn; exact Submodule.subset_span ⟨hfR, fun R' h => by simp at h⟩⟩
    · exact admissibleIdealExtendsByClosure k K 0 F (normalizedBlowup X J) V c hFW hVW hV
        (fun R hR => let ⟨A, hA, hRA, hAV⟩ := hVW.2 R hR; ⟨A, hA, trivialGrading_inv A, hRA, hAV⟩)
        ⟨hc.1, trivialGrading_isInvariantIdeal hc.1, hc.2⟩
  obtain ⟨⟨hcI, -, hcC⟩, hceq⟩ := hcbar
  obtain ⟨J', ⟨hJ'I, -, hJ'C⟩, hJ'eq⟩ := (modelProperties k).isModel_normalizedBlowup hFW ⟨hcI, trivialGrading_isInvariantIdeal hcI, hcC⟩
  have hres := (ChartProperties.normalizedBlowupChartDescription k).res hWv hcI hVW
  have hcong : normalizedBlowup V c = normalizedBlowup V (extendByClosure V c) := (ChartProperties.normalizedBlowupChartDescription k).congr (fun R hR => (hceq R hR).symm)
  have hW''v : IsNormalVariety (normalizedBlowup (normalizedBlowup X J) (extendByClosure V c)) := ((ChartProperties.normalizedBlowupChartDescription k).var hWv hcI).1
  refine ⟨hcI, hceq, hcC, ?_, ?_, ?_⟩
  · refine ⟨J', hJ'I, fun R hR => by have := hJ'C R hR; rwa [show F.space = X from rfl, show F.π = nonGoodLocusIdeal D X from rfl, hps R hR] at this, hJ'eq, ?_⟩
    intro R'' hR''
    have hR''0 := hR''
    obtain ⟨R, hR, -, -, -, -, -, -, hdom⟩ := hR''0
    obtain ⟨g, hg0, hg⟩ := hprinc R hR
    refine ⟨g, hg0, ?_⟩
    have hloc : IsLocalSubalgebra R'' := by
      obtain ⟨A, -, hRA, -⟩ := (ChartProperties.normalVarietyProperties k).pt hW''v hR''
      exact ((ChartProperties.subalgebraSpectrumProperties k).spec_iff.1 hRA).1
    have hover : LiesOver (normalizedBlowup X J) X := hvar.2.2.1.1
    rw [← (ChartProperties.idealSheafAxioms k).pull_pull hXv hWv hover hloc ⟨R, hR, hdom⟩, (ChartProperties.idealSheafAxioms k).pull_at hWv hR hloc hdom, hg,
      spanIn_over_larger_of_spanIn hdom.1]
  · rw [hcong, hres.1]; rfl
  · rw [hcong]; exact hres.2

end Foliation.Curves.GlobalStep
