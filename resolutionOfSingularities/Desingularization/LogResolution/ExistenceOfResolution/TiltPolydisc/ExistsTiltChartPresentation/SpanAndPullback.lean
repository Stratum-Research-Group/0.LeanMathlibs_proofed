import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDimensionOverFinite.ChartDimensionCondition
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistenceOfChartPresentations
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.RegularLogCoordinateConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.FrameOfOpenConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.SpanAndPullback
section
section
universe u

section
variable {kb Kb : Type u} [CommRing kb] [Field Kb] [Algebra kb Kb]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.dominates_refl (R : Subalgebra kb Kb) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates R R := ⟨le_rfl, subset_rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.dominates_trans {R1 R2 R3 : Subalgebra kb Kb} (h12 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates R1 R2) (h23 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates R2 R3) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates R1 R3 := ⟨h23.1.trans h12.1, h23.2.trans h12.2⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.spanIn_mono {R R' : Subalgebra kb Kb} (h : R ≤ R') {S : Set Kb} : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R S ⊆ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' S := by
  intro x hx
  change x ∈ Submodule.span R S at hx
  change x ∈ Submodule.span R' S
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
  | smul r y _ hy =>
    have hr : (r • y : Kb) = (⟨r, h r.2⟩ : R') • y := rfl
    rw [hr]
    exact Submodule.smul_mem _ _ hy

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.spanIn_subset_of_subset {R : Subalgebra kb Kb} {S T : Set Kb} (h : S ⊆ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R T) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R S ⊆ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R T := by
  intro x hx
  exact (Submodule.span_le.2 h) hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.mem_spanIn_of_mem {R : Subalgebra kb Kb} {S : Set Kb} {x : Kb} (hx : x ∈ S) : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R S :=
  Submodule.subset_span hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.le_of_mem_spec {A R : Subalgebra kb Kb} (hR : R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A) : A ≤ R := by
  obtain ⟨q, -, rfl⟩ := hR
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.pullback_spec_eq_spanIn_of_dominates {A : Subalgebra kb Kb} {π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf kb Kb} {g : Kb} (hπ : ∀ R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A, π R = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {g})
    {R' R0 : Subalgebra kb Kb} (hR0 : R0 ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A) (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates R' R0) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A) π R' = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' {g} := by
  apply Set.Subset.antisymm
  · apply _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.spanIn_subset_of_subset
    rintro f ⟨R, hR, hdR, hf⟩
    rw [hπ R hR] at hf
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.spanIn_mono hdR.1 hf
  · apply _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.spanIn_subset_of_subset
    rintro f rfl
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.mem_spanIn_of_mem
    exact ⟨R0, hR0, hd, by rw [hπ R0 hR0]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.mem_spanIn_of_mem rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.pullback_eq_spanIn_of_dominates_of_isNormalVariety [FaithfulSMul kb Kb] (hV : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties kb) {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace kb Kb} (hX : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalVariety X) {π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf kb Kb}
    {A : Subalgebra kb Kb} (hAX : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A ⊆ X) {g : Kb} (hπ : ∀ R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback X π R = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {g})
    {R' R0 : Subalgebra kb Kb} (hR0 : R0 ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A) (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates R' R0) (hloc : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsLocalSubalgebra R') :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback X π R' = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' {g} := by
  apply Set.Subset.antisymm
  · apply _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.spanIn_subset_of_subset
    rintro f ⟨R'', hR'', hd'', hf⟩
    have heq : R'' = R0 := hV.dom_eq hX hR'' (hAX hR0) hloc hd'' hd
    subst heq
    have hmem : f ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback X π R'' := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.mem_spanIn_of_mem ⟨R'', hR'', _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.dominates_refl _, hf⟩
    rw [hπ R'' hR0] at hmem
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.spanIn_mono hd.1 hmem
  · apply _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.spanIn_subset_of_subset
    rintro f rfl
    have hg : f ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback X π R0 := by rw [hπ R0 hR0]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.mem_spanIn_of_mem rfl
    have hg' : f ∈ Submodule.span R0 {f | ∃ R ∈ X, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates R0 R ∧ f ∈ π R} := hg
    have hsub : {f | ∃ R ∈ X, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates R0 R ∧ f ∈ π R} ⊆ {f | ∃ R ∈ X, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates R' R ∧ f ∈ π R} :=
      fun y ⟨R'', hR'', hd'', hy⟩ => ⟨R'', hR'', _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.dominates_trans hd hd'', hy⟩
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.spanIn_mono hd.1 (Submodule.span_mono hsub hg')

end
end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltChartPresentation.SpanAndPullback
