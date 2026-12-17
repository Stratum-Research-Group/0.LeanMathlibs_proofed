import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.EventuallyMinimalGenerators
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.ResidueFieldAtLevel
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.NormalizationForms
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.LevelModelConditions
import Mathlib
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.FunctionFieldResidueMap
import Desingularization.SemistableReduction.FormDescent.Dilatations.BlowupIdealForms
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
import Desingularization.SemistableReduction.FormDescent.Toroidalization.RelativeResolutionInduction
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
open scoped BigOperators NNReal
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
open Desingularization.SemistableReduction.LevelIdeals.RestrictedLocalization
open Desingularization.SemistableReduction.LevelIdeals.RestrictedLocalization
universe u

theorem eventuallyExistsMinGenAtLevel_of_fieldFormsDirected {kk : Type u} [Field kk] (g : RankOneBase kk) (hne : ∀ A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE, Nonempty (FunctionFieldForm g A.K)) (hD : FieldFormsDirected.{u})
    (hFormOfHorizontalLocalization : FormOfHorizontalLocalization.{u}) (hFF : FormOfExtendedSubmoduleEq.{u}) : EventuallyExistsMinGenAtLevel g := by
  classical
  intro A ξ c y hξ h1 hy
  have hU := isUnitIn_uniformizer_of_one_mem_boundaryIdeal A hξ h1
  obtain ⟨⟨s, -, -, hch, hW⟩, -⟩ := A.F.var
  have hξ' : ξ ∈ ⋃ A₀ ∈ s, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A₀ := hW ▸ hξ
  simp only [Set.mem_iUnion] at hξ'
  obtain ⟨A₀, hA₀, p, hp, rfl⟩ := hξ'
  obtain ⟨L0⟩ := hne A
  obtain ⟨La, -, hya⟩ := exists_le_forall_mem_range_inclusion hD L0 (Finset.univ.image y)
  obtain ⟨L₁, hL1, hL⟩ := hFormOfHorizontalLocalization kk g A.K La A₀ p (hch A₀ hA₀).1 hp hU
  refine ⟨L₁, fun L hL' => ?_⟩
  set ξ := Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A₀ p with hξdef
  have hyL : ∀ l, ∃ z : L.FormField, L.incl z = y l := fun l =>
    exists_inclusion_eq_of_le (hL1.trans hL') (hya (y l) (Finset.mem_image_of_mem _ (Finset.mem_univ l)))
  choose ys hys using hyL
  have hchL : IsChartDefinedOverForm L ξ := (hL L hL').1
  refine ⟨ys, ?_, fun w hw hmem l => ?_⟩
  · set I' : Set L.FormField := (Submodule.span (L.restrictSubalgebra ξ) (Set.range ys) : Set L.FormField) with hI'
    have hupI : L.extendIdeal ξ I' = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ := by
      rw [hy.1]
      show (Submodule.span ξ (L.incl '' I') : Set A.K) = (Submodule.span ξ (Set.range y) : Set A.K)
      congr 1
      apply le_antisymm
      · refine Submodule.span_le.2 ?_
        rintro _ ⟨z, hz, rfl⟩
        have := inclusion_mem_span_image L ξ hz
        rwa [show L.incl '' Set.range ys = Set.range y from by ext; simp [hys]] at this
      · refine Submodule.span_mono ?_
        rintro _ ⟨l, rfl⟩
        exact ⟨ys l, Submodule.subset_span ⟨l, rfl⟩, hys l⟩
    have hff := hFF kk g A.K L ξ (Or.inl hchL) I' (by
      show ((Submodule.span (L.restrictSubalgebra ξ) ((Submodule.span (L.restrictSubalgebra ξ) (Set.range ys) : Submodule (L.restrictSubalgebra ξ) L.FormField) : Set L.FormField)) : Set L.FormField) = I'
      rw [Submodule.span_eq])
    apply Set.Subset.antisymm
    · intro x hx
      have hx' : L.incl x ∈ L.extendIdeal ξ I' := by rw [hupI]; exact (mem_nonunitsIn_restrictSubalgebra_iff L ξ x).1 hx
      have : x ∈ L.restrictSet (L.extendIdeal ξ I') := hx'
      rw [hff] at this; exact this
    · intro x hx
      have hx1 : x ∈ L.restrictSet (L.extendIdeal ξ I') := by rw [hff]; exact hx
      exact (mem_nonunitsIn_restrictSubalgebra_iff L ξ x).2 (hupI ▸ hx1)
  · have h2 : ∑ l, L.incl (w l) * y l ∈ (Submodule.span ξ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ) * Submodule.span ξ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ) : Submodule ξ A.K) := by
      have := inclusion_mem_sq_span_nonunitsIn L ξ hmem
      simpa [map_sum, map_mul, hys] using this
    exact (mem_nonunitsIn_restrictSubalgebra_iff L ξ (w l)).2 (hy.2 (fun l => L.incl (w l)) (fun l => hw l) h2 l)

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
