import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.FormOfVarietyAndIdeal
import Desingularization.SemistableReduction.ResidueCharP.NormalizedBlowups.FiniteChartCover
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.FieldFormsDirected
import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormModels
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IdealFormsOnCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.PresentationFamilies
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SingleIdealOfNormalizedBlowup
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra

open Desingularization.SemistableReduction.LevelIdeals.FiniteChartCover in
theorem existsFormWithVarietyAndIdealOnCharts : ExistsFormWithVarietyAndIdealOnCharts.{u} := by
  classical
  intro p _ kk _ _ _ g _ K _ _ X I _ hV hI L₁
  obtain ⟨cs, hfin, -, hch, hXeq⟩ := hV.1
  have hsub : ∀ A ∈ cs, spec A ⊆ X := fun A hA => by
    rw [hXeq]
    exact fun Q hQ => Set.mem_iUnion₂.2 ⟨A, hA, hQ⟩
  choose! S hSf hSA _ hS using fun A (hA : A ∈ cs) => hI A (hch A hA) (hsub A hA)
  choose! G hG using fun A (hA : A ∈ cs) => (hch A hA).1
  have hbig : (⋃ A ∈ cs, (S A ∪ (G A : Set K))).Finite :=
    hfin.biUnion fun A hA => (hSf A hA).union (G A).finite_toSet
  obtain ⟨L₂, h12, h2⟩ := exists_le_forall_mem_range_inclusion L₁ hbig.toFinset
  refine ⟨L₂, h12, fun L hL => ?_⟩
  have hr : ∀ A ∈ cs, S A ∪ (G A : Set K) ⊆ Set.range L.incl := by
    intro A hA x hx
    obtain ⟨y, hy⟩ := h2 x (hbig.mem_toFinset.2 (Set.mem_iUnion₂.2 ⟨A, hA, hx⟩))
    obtain ⟨z, hz⟩ := FormsOverSubfield.exists_inclusion_eq_of_le hL y
    exact ⟨z, hz.trans hy⟩
  have hcl : ∀ A ∈ cs, IsChartDefinedOverForm L A := by
    intro A hA
    have h1 := isChartDefinedOverForm_adjoin L (G A : Set K) (Set.subset_union_right.trans (hr A hA))
    rwa [hG A hA] at h1
  have hcov : IsCoveredByFiniteChartsAtLevel L X I := by
    refine ⟨cs, hfin, fun A hA => ⟨hch A hA, hcl A hA, L.incl ⁻¹' S A,
      (hSf A hA).preimage L.incl.injective.injOn,
      fun y hy => hSA A hA hy, fun R hR => ?_⟩, hXeq⟩
    rw [Set.image_preimage_eq_of_subset (Set.subset_union_left.trans (hr A hA))]
    exact hS A hA R hR
  refine ⟨⟨cs, hfin, fun A hA => ⟨hch A hA, hcl A hA⟩, hXeq⟩, fun A hAc hAl hAX => ?_⟩
  obtain ⟨T, hTf, hTA, -, hT⟩ := hI A hAc hAX
  refine hcov.exists_finite_generators_of_span_eq hAc.1 hAl hTf hT
    (fun f => ⟨fun hf => ⟨ChartGradings.span_subset_of_subset hTA hf, fun R hR hAR => ?_⟩, ?_⟩)
  · have hRA : R ∈ spec A := mem_spec_of_isSeparatedVariety hV hAX hR hAR
    rw [hT R hRA]
    exact LocalSubalgebras.mem_span_iff_forall_mem_spec.1 hf R hRA
  · rintro ⟨-, hf⟩
    refine LocalSubalgebras.mem_span_iff_forall_mem_spec.2 fun R hR => ?_
    rw [← hT R hR]
    exact hf R (hAX hR) (LocalSubalgebras.le_of_mem_spec hR)

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
