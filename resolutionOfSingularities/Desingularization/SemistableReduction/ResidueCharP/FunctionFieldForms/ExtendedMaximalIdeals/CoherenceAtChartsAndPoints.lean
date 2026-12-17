import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.NoetherianLocalization
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormConsequences
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.HorizontalLocalizationForm
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.EssentialFiniteType
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.Basic
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

theorem isCoherentAtChartsAndPoints_valuation {kk : Type u} [Field kk] (g : RankOneBase kk) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.IsCoherentAtChartsAndPoints g.vE := by
  intro K _ _ R hR I J hI hJ
  classical
  obtain ⟨S, rfl⟩ := hI
  obtain ⟨T, rfl⟩ := hJ
  let gens : Finset K := S.image Subtype.val ∪ T.image Subtype.val
  have hsp : ∀ L : FunctionFieldForm g K, (∀ x ∈ gens, ∃ y : L.FormField, L.incl y = x) →
      (∀ x ∈ S, ∃ y : L.FormField, L.incl y = (x : K)) ∧ (∀ x ∈ T, ∃ y : L.FormField, L.incl y = (x : K)) :=
    fun L h =>
      ⟨fun x hx => h _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)),
       fun x hx => h _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))⟩
  rcases hR with hAc | ⟨A, hAc, p, hp, rfl⟩
  · obtain ⟨L₀⟩ := fieldFormExists kk g K (essFiniteTypeOfFG kk g K R hAc.1 hAc.2.1)
    obtain ⟨La, -, hcha, -⟩ := exists_le_isChartDefinedOverForm_and_mem_range fieldFormsDirected L₀ R hAc.1 0
    obtain ⟨L, hLaL, hgen⟩ := exists_le_forall_mem_finset_mem_range fieldFormsDirected La gens
    have hch : IsChartDefinedOverForm L R := (hasFormMonotone kk g K La L hLaL).1 R hcha
    exact fg_inf_and_fg_colon_span_of_isNoetherianRing L R (isNoetherianRing_restrictSubalgebra L R hAc.1 hch)
      (fun I J hI hJ hIl hJl => (idealFormStableInterColonComap kk g K L R R hch hch le_rfl).1 I J hI hJ hIl hJl) S T
      (hsp L hgen).1 (hsp L hgen).2
  · obtain ⟨L₀⟩ := fieldFormExists kk g K (essFiniteTypeOfFG kk g K A hAc.1 hAc.2.1)
    obtain ⟨La, -, hcha, -⟩ := exists_le_isChartDefinedOverForm_and_mem_range fieldFormsDirected L₀ A hAc.1 0
    by_cases hU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) (algebraMap g.Eb K g.π)
    · obtain ⟨L₁, hLa₁, hL⟩ := formOfHorizontalLocalization kk g K La A p hAc.1 hp hU
      obtain ⟨L, h1L, hgen⟩ := exists_le_forall_mem_finset_mem_range fieldFormsDirected L₁ gens
      obtain ⟨hchR, hdn⟩ := hL L h1L
      have hch : IsChartDefinedOverForm L A := (hasFormMonotone kk g K La L (hLa₁.trans h1L)).1 A hcha
      have hN : IsNoetherianRing (L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) := by
        rw [hdn]
        exact isNoetherianRing_localizationAt _ _ (Ideal.comap_isPrime (L.restrictSubalgebraHom A) p) (isNoetherianRing_restrictSubalgebra L A hAc.1 hch)
      exact fg_inf_and_fg_colon_span_of_isNoetherianRing L _ hN
        (fun I J hI hJ hIl hJl => (idealFormStableInterColonComap kk g K L _ _ hchR hchR le_rfl).1 I J hI hJ hIl hJl) S T
        (hsp L hgen).1 (hsp L hgen).2
    · have hV : IsVertical g (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) :=
        ⟨Subalgebra.algebraMap_mem _ (⟨g.π, g.π_lt.le⟩ : g.vE.integer), hU⟩
      obtain ⟨L, hLaL, hgen⟩ := exists_le_forall_mem_finset_mem_range fieldFormsDirected La gens
      have hch : IsChartDefinedOverForm L A := (hasFormMonotone kk g K La L hLaL).1 A hcha
      obtain ⟨hpt, hdn⟩ := formOfVerticalLocalization kk g K L A p hp hch hV
      have hN : IsNoetherianRing (L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) := by
        rw [hdn]
        exact isNoetherianRing_localizationAt _ _ (Ideal.comap_isPrime (L.restrictSubalgebraHom A) p) (isNoetherianRing_restrictSubalgebra L A hAc.1 hch)
      exact fg_inf_and_fg_colon_span_of_isNoetherianRing L _ hN
        (fun I J _ _ hIl hJl => let h := idealFormStableAtVerticalPoint kk g K L _ hV hpt I J hIl hJl; ⟨h.1, h.2.2.2⟩) S T
        (hsp L hgen).1 (hsp L hgen).2

end Desingularization.SemistableReduction.LevelIdeals
