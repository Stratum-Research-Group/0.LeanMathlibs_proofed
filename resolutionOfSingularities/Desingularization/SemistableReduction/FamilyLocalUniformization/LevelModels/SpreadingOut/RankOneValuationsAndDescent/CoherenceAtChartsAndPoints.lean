import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.NoetherianLocalization
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.FunctionFieldFormExistence
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.EssFiniteTypeOfFGFractionField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.Basic
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

theorem isCoherentAtChartsAndPoints_valuation {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.IsCoherentAtChartsAndPoints g.vE := by
  intro K _ _ R hR I J hI hJ
  classical
  obtain ⟨S, rfl⟩ := hI
  obtain ⟨T, rfl⟩ := hJ
  let gens : Finset K := S.image Subtype.val ∪ T.image Subtype.val
  have hsp : ∀ L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K, (∀ x ∈ gens, ∃ y : L.formField, L.incl y = x) →
      (∀ x ∈ S, ∃ y : L.formField, L.incl y = (x : K)) ∧ (∀ x ∈ T, ∃ y : L.formField, L.incl y = (x : K)) := fun L h =>
    ⟨fun x hx => h _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)),
     fun x hx => h _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))⟩
  rcases hR with hAc | ⟨A, hAc, p, hp, rfl⟩
  · obtain ⟨L₀⟩ := Desingularization.SemistableReduction.LevelSubrings.existsForm kk g K (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.essFiniteTypeOfFGFractionField kk g K R hAc.1 hAc.2.1)
    obtain ⟨La, -, hcha, -⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_ge_isChartDefinedOver_and_mem_range Desingularization.SemistableReduction.LevelSubrings.formsDirected L₀ R hAc.1 0
    obtain ⟨L, hLaL, hgen⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_ge_forall_mem_range_embedding Desingularization.SemistableReduction.LevelSubrings.formsDirected La gens
    have hch : Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L R := (Desingularization.SemistableReduction.LevelSubrings.definedOver_mono kk g K La L hLaL).1 R hcha
    exact Desingularization.SemistableReduction.LevelSubrings.fg_inf_span_and_fg_colon_span L R (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isNoetherianRing_comapSubalgebra L R hAc.1 hch)
      (fun I J hI hJ hIl hJl => (Desingularization.SemistableReduction.LevelSubrings.chartIdealOperationsDefinedOver kk g K L R R hch hch le_rfl).1 I J hI hJ hIl hJl) S T
      (hsp L hgen).1 (hsp L hgen).2
  · obtain ⟨L₀⟩ := Desingularization.SemistableReduction.LevelSubrings.existsForm kk g K (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.essFiniteTypeOfFGFractionField kk g K A hAc.1 hAc.2.1)
    obtain ⟨La, -, hcha, -⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_ge_isChartDefinedOver_and_mem_range Desingularization.SemistableReduction.LevelSubrings.formsDirected L₀ A hAc.1 0
    by_cases hU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) (algebraMap g.Eb K g.π)
    · obtain ⟨L₁, hLa₁, hL⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.horizontalLocalizationEventuallyChart kk g K La A p hAc.1 hp hU
      obtain ⟨L, h1L, hgen⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_ge_forall_mem_range_embedding Desingularization.SemistableReduction.LevelSubrings.formsDirected L₁ gens
      obtain ⟨hchR, hdn⟩ := hL L h1L
      have hch : Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L A := (Desingularization.SemistableReduction.LevelSubrings.definedOver_mono kk g K La L (hLa₁.trans h1L)).1 A hcha
      have hN : IsNoetherianRing (L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) := by
        rw [hdn]; exact Desingularization.SemistableReduction.LevelSubrings.isNoetherianRing_localizationAt _ _ (Ideal.comap_isPrime (L.comapSubalgebraHom A) p) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isNoetherianRing_comapSubalgebra L A hAc.1 hch)
      exact Desingularization.SemistableReduction.LevelSubrings.fg_inf_span_and_fg_colon_span L _ hN
        (fun I J hI hJ hIl hJl => (Desingularization.SemistableReduction.LevelSubrings.chartIdealOperationsDefinedOver kk g K L _ _ hchR hchR le_rfl).1 I J hI hJ hIl hJl) S T
        (hsp L hgen).1 (hsp L hgen).2
    · have hV : Desingularization.SemistableReduction.LevelSubrings.IsVertical g (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) :=
        ⟨Subalgebra.algebraMap_mem _ (⟨g.π, g.π_lt.le⟩ : g.vE.integer), hU⟩
      obtain ⟨L, hLaL, hgen⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_ge_forall_mem_range_embedding Desingularization.SemistableReduction.LevelSubrings.formsDirected La gens
      have hch : Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L A := (Desingularization.SemistableReduction.LevelSubrings.definedOver_mono kk g K La L hLaL).1 A hcha
      obtain ⟨hpt, hdn⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.seriesIsOfLevel_refinement kk g K L A p hp hch hV
      have hN : IsNoetherianRing (L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) := by
        rw [hdn]; exact Desingularization.SemistableReduction.LevelSubrings.isNoetherianRing_localizationAt _ _ (Ideal.comap_isPrime (L.comapSubalgebraHom A) p) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.isNoetherianRing_comapSubalgebra L A hAc.1 hch)
      exact Desingularization.SemistableReduction.LevelSubrings.fg_inf_span_and_fg_colon_span L _ hN
        (fun I J _ _ hIl hJl => let h := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.functionFieldForm_kernel_refinement kk g K L _ hV hpt I J hIl hJl; ⟨h.1, h.2.2.2⟩) S T
        (hsp L hgen).1 (hsp L hgen).2

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
