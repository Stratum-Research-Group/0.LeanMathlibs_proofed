import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.ContractionFiniteness
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.FieldOfDefinition
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

theorem contractionFGOfConstantMem_valuation {kk : Type u} [Field kk] (g : RankOneBase kk) : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ContractionFGOfConstantMem g.vE := by
  intro K _ _ z ξ hz hξ hzξ hvert S hSf hSξ ⟨c, hc0, hc1, hcS⟩
  classical
  obtain ⟨A, hAc, hzA⟩ := hz
  obtain ⟨A', hAc', hξA⟩ := hξ
  have hVξ : IsVertical g ξ := hvert g.π g.π_lt
  have hVz : IsVertical g z := ⟨algebraMap_valuedField_mem_subalgebra_of_valuation_le_one z g.π_lt.le, fun h => hVξ.2 ⟨hzξ h.1, h.2.1, hzξ h.2.2⟩⟩
  obtain ⟨p, hp, rfl⟩ := hzA
  obtain ⟨p', hp', rfl⟩ := hξA
  obtain ⟨L₀⟩ := fieldFormExists kk g K (essFiniteTypeOfFG kk g K A hAc.1 hAc.2.1)
  obtain ⟨La, -, hcha, -⟩ := exists_le_isChartDefinedOverForm_and_mem_range fieldFormsDirected L₀ A hAc.1 0
  obtain ⟨Lb, hLab, hchb, -⟩ := exists_le_isChartDefinedOverForm_and_mem_range fieldFormsDirected La A' hAc'.1 0
  obtain ⟨L, hLbL, hgen⟩ := exists_le_forall_mem_finset_mem_range fieldFormsDirected Lb hSf.toFinset
  have hch : IsChartDefinedOverForm L A := (hasFormMonotone kk g K La L (hLab.trans hLbL)).1 A hcha
  have hch' : IsChartDefinedOverForm L A' := (hasFormMonotone kk g K Lb L hLbL).1 A' hchb
  obtain ⟨hptz, hdn⟩ := formOfVerticalLocalization kk g K L A p hp hch hVz
  obtain ⟨hptξ, -⟩ := formOfVerticalLocalization kk g K L A' p' hp' hch' hVξ
  have hN : IsNoetherianRing (L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) := by
    rw [hdn]
    exact isNoetherianRing_localizationAt _ _ (Ideal.comap_isPrime (L.restrictSubalgebraHom A) p) (isNoetherianRing_restrictSubalgebra L A hAc.1 hch)
  have hsub : (hSf.toFinset : Set K) ⊆ L.incl '' Set.univ := fun x hx => by
    obtain ⟨y, hy⟩ := hgen x hx
    exact ⟨y, trivial, hy⟩
  obtain ⟨s, -, hs⟩ := Finset.subset_set_image_iff.mp hsub
  have hI' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A' p') S
      = L.extendIdeal (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A' p') (s : Set L.FormField) := by
    rw [FunctionFieldFormOver.extendIdeal, ← Finset.coe_image, hs, hSf.coe_toFinset]
  have hIl : IsIdealDefinedOverForm L _ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A' p') S) := hI' ▸ isIdealDefinedOverForm_extendIdeal L _ _
  obtain ⟨n, hn⟩ := exists_valuation_pow_div_le_one hc0 L.lt
  obtain ⟨x, hx, hxe⟩ := exists_mem_algebraMap_pow_eq_mul (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A' p') hc0 hn
  have hϖ : algebraMap g.Eb K (L.ϖ ^ n) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A' p') S := by
    rw [hxe, mul_comm]
    have := Submodule.smul_mem (Submodule.span (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A' p') S)
      (⟨x, hx⟩ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A' p') hcS
    rw [Subalgebra.smul_def, smul_eq_mul] at this
    exact this
  have hsubξ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A' p') S ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A' p' :=
    fun y hy => mem_of_mem_span_of_subset_closed _ _ S (zero_mem _) (fun a ha b hb => add_mem ha hb)
      (fun r hr a ha => mul_mem hr ha) hSξ y hy
  have h3 := idealFormComapOfPowUniformizerMem kk g K L _ _ hVz hVξ hptz hptξ hzξ _ n hsubξ hIl hϖ
  obtain ⟨T, hTf, -, hT⟩ := exists_finite_span_eq_of_isNoetherianRing L _ hN _ Set.inter_subset_right h3
  refine ⟨T, hTf, ?_⟩
  rw [← hT]
  ext f
  exact and_comm

end Desingularization.SemistableReduction.LevelIdeals
