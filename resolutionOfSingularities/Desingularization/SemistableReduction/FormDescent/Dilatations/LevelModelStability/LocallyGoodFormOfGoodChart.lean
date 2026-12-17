import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ChartSpecDescent
import Mathlib
import Desingularization.SemistableReduction.FormDescent.ChartFormDescent.ChartFormDescent
import Desingularization.SemistableReduction.FormDescent.Dilatations.BlowupIdealForms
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
import Desingularization.SemistableReduction.FormDescent.Toroidalization.RelativeResolutionInduction
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
open scoped NNReal

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

universe u

theorem locallyGoodForm_of_goodChart {kk : Type u} [Field kk] (g : RankOneBase kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] (hne : ∀ A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE, Nonempty (FunctionFieldForm g A.K))
    (hGC : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartNearGoodPoint g.vE) : EventuallyLogSmoothVerticalPointsOfForm g := by
  classical
  intro A ξ c D a₁ hIn
  obtain ⟨⟨s, hs, -, hch, hV⟩, -⟩ := hIn.var
  have hcov := logChartCoverOfGoodCharts_of_logChartNearGoodPoint g hGC D.K' (groundConstantIdealOnBase g D.K') _
    ⟨s, hs, fun A' hA' => ⟨hch A' hA', {algebraMap g.Eb D.K' g.π}, Set.finite_singleton _,
      Set.singleton_subset_iff.2 (A'.algebraMap_mem (⟨g.π, g.π_lt.le⟩ : g.vE.integer)), fun _ _ => rfl⟩, hV⟩
    (fun R hR => (hIn.good R hR).1)
  obtain ⟨sE, sK, hfin⟩ := levelFormLogChartedOfLogChartCover g D.K' _ _ hcov
  have hsurj : Function.Surjective D.ρ := D.res.res.1
  obtain ⟨L₀, hL₀⟩ := eventuallyLarge_levelContains fieldFormsDirected g A.K (hne A) sE
    (sK.image fun x => ((Function.surjInv hsurj x : ξ) : A.K))
  refine ⟨L₀, fun L hL Rd Fm T hT _ => ?_⟩
  have hLH : LevelContains Fm.toFunctionFieldForm sE sK := by
    refine ⟨fun c hc => (hL₀ L hL).1 c hc, fun x hx => ?_⟩
    obtain ⟨w, hw⟩ := (hL₀ L hL).2 _ (Finset.mem_image_of_mem _ hx)
    have hw' : w ∈ L.restrictSubalgebra ξ := by
      show L.incl w ∈ ξ
      rw [hw]
      exact (Function.surjInv hsurj x).2
    refine ⟨Rd.ρs ⟨w, hw'⟩, ?_⟩
    show Fm.ι (Rd.ρs ⟨w, hw'⟩) = x
    rw [Fm.tie]
    have hdn : L.restrictSubalgebraHom ξ ⟨w, hw'⟩ = Function.surjInv hsurj x := Subtype.ext hw
    rw [hdn, Function.surjInv_eq hsurj]
  exact hfin Fm.toFunctionFieldForm hLH T hT

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
