import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.LogCoordinateDefs
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.VerticalLocalizationForm
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.HorizontalLocalizationForm
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.IntegersSplit
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.LinearIndependenceOverFieldForm
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.AdjoinForm
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.Noetherian
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.IntegrallyClosedReducedFiber
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.FieldFormsDirected
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.FieldFormExistence
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.EssentialFiniteType
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.SubfieldInclusion
import Desingularization.SemistableReduction.FormDescent.FunctionFieldForms.LevelBlowupCharts.LogCoordsAtVerticalPoint
import Mathlib
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.LogCoordinateDescent
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.SemistableRefinement
import Desingularization.SemistableReduction.FormDescent.DiscreteSubfields.DiscreteSubfieldLevels
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.GroundResidueMap
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FunctionFieldForms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.JacobianParametersOverIntegers
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormModels
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IdealFormsOnCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.PresentationFamilies
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

private theorem isAffineChart_restrictSubalgebra {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (A : Subalgebra g.vE.integer K) (hA : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A) (hch : IsChartDefinedOverForm L A) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart (L.restrictSubalgebra A) := by
  refine ⟨?_, fun z => ?_, fun x hx => ?_⟩
  · obtain ⟨s, hs⟩ := exists_finset_eq_adjoin_inclusion L A hA.1 hch
    rw [hs, (adjoinHasForm kk g K L s).2]
    exact Subalgebra.fg_adjoin_finset s
  · have hb : (⊥ : Ideal A).IsPrime := Ideal.isPrime_bot
    have hz : z ∈ L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A ⊥) := by
      show L.incl z ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A ⊥
      obtain ⟨a, ha, b, hb', hb0, e⟩ := hA.2.1 (L.incl z)
      rw [e, div_eq_mul_inv]
      refine Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl ha))
        (Algebra.subset_adjoin (Or.inr ⟨⟨b, hb'⟩, ?_, rfl⟩))
      rw [Ideal.mem_bot]
      exact fun h => hb0 (congrArg Subtype.val h)
    obtain ⟨a, d, had, ha, hd, e⟩ := L.exists_mul_eq_of_mem_restrictSubalgebra_localizationAt A hch hb hz
    have hd0 : d ≠ 0 := fun h => hd (by
      rw [Ideal.mem_bot]; exact Subtype.ext (by show L.incl d = 0; rw [h, map_zero]))
    exact ⟨a, ha, d, had, hd0, by rw [← e, mul_div_cancel_right₀ _ hd0]⟩
  · have h : IsIntegral A (L.incl x) := hx.map_of_comp_eq (L.restrictSubalgebraHom A) L.incl (by ext y; rfl)
    exact hA.2.2 _ h

theorem existsFormContainingLogCoordsAtVerticalPoint : ExistsFormContainingLogCoordsAtVerticalPoint.{u} := by
  classical
  intro kk _ _ g K _ _ R πR hR hV C f
  obtain ⟨A, hA, p, hp, rfl⟩ := hR
  obtain ⟨L₀⟩ := fieldFormExists kk g K (essFiniteTypeOfFG kk g K A hA.1 hA.2.1)
  obtain ⟨t, ht⟩ := hA.1
  obtain ⟨L, -, hL⟩ := exists_le_forall_mem_finset_mem_range fieldFormsDirected L₀
    (t ∪ {f} ∪ Finset.univ.image (fun i => (C.e i : K)) ∪ Finset.univ.image C.y ∪ Finset.univ.image C.W ∪
      Finset.univ.image (fun q : Fin C.m × Fin C.r => algebraMap g.Eb K (C.t q.1 q.2 : g.Eb)))
  have hsub : (t : Set K) ⊆ L.incl '' Set.univ := by
    intro z hz
    obtain ⟨y, hy⟩ := hL z (by simp only [Finset.mem_union]; have := Finset.mem_coe.1 hz; tauto)
    exact ⟨y, trivial, hy⟩
  obtain ⟨t', -, ht'⟩ := Finset.subset_set_image_iff.mp hsub
  have hch : IsChartDefinedOverForm L A := by
    have h1 := (adjoinHasForm kk g K L t').1
    rw [← Finset.coe_image, ht', ht] at h1
    exact h1
  refine ⟨L, hL f (by simp), (formOfVerticalLocalization_of_split_of_linearIndep integersSplitOverLevelIntegers linearIndepOverFieldFormOfLevelField kk g K L A p hp hch hV).1,
    ⟨L.restrictSubalgebra A, isAffineChart_restrictSubalgebra L A hA hch, p.comap (L.restrictSubalgebraHom A), Ideal.comap_isPrime _ _, restrictSubalgebra_localizationAt_eq L hch hp⟩,
    ?_, ?_, ?_, ?_⟩
  · intro i
    exact hL _ (by simp)
  · intro i
    exact hL _ (by simp)
  · intro i
    exact hL _ (by simp)
  · intro s i
    obtain ⟨y, hy⟩ := hL (algebraMap g.Eb K (C.t s i : g.Eb)) (by
      simp only [Finset.mem_union]
      exact Or.inr (Finset.mem_image.2 ⟨(s, i), Finset.mem_univ _, rfl⟩))
    exact L.mem_subfield_of_inclusion_eq_algebraMap hy

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
