import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.FiniteChartCover
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.ResidueChartSpec
import Mathlib
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.ChartDominationOfFormValuation
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.CoefficientPreservation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.UnitScalingRadical
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.StandingHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.LogBlowupsAndGaussPoints
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.FormValuationHypotheses
import Desingularization.SemistableReduction.FormDescent.Dilatations.BlowupIdealForms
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

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
variable {kk : Type u} [Field kk] {g : RankOneBase kk}

set_option maxHeartbeats 800000 in
theorem existsFiniteChartCover_of_levelModelStrictStability (hLevelModelStrictStability : LevelModelStrictStability g) (hs : ExistsFormModelOfDefinedOverForm.{u}) (hL : ∀ {K : Type u} [Field K] [Algebra g.Eb K] (M : FunctionFieldForm g K), FormValuationHypotheses M) : ExistsFiniteChartCover g := by
  classical
  intro A L 𝔰 Y hok hmod hY m hm i
  have hBL := (hL L).base
  have hVL := (hL L).var
  have hW : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (levelModel A L 𝔰) := ((hL L).normalized_blowup_charts.var hok.var hmod.idl).1
  obtain ⟨sp⟩ := hs kk g g.E₀ A.K A.variety L A.F.var hok.cov
  have hA₀ := sp.chart (m.A i) (m.chart i).1 (m.chart i).2.1 (hok.pres m hm i).1
  let A₀ := L.restrictSubalgebra (m.A i)
  let U : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField := Y ∩ {R ∈ levelModel A L 𝔰 | A₀ ≤ R}
  have hU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsOpenSubspace U (levelModel A L 𝔰) := hVL.inter hY (hVL.above hW hA₀.1.1).1
  have hch : ∀ R : {R // R ∈ U}, ∃ A', Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A' ∧ (R : Subalgebra L.valuation.integer L.FormField) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A' ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A' ⊆ U :=
    fun R => hU.2 R R.2
  choose Ch hCh1 hCh2 hCh3 using hch
  have hopen : ∀ R : {R // R ∈ U}, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsOpenSubspace (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Ch R)) (levelModel A L 𝔰) := fun R =>
    ⟨(hCh3 R).trans (fun x hx => hx.2.1), fun S hS => ⟨Ch R, hCh1 R, hS, subset_rfl⟩⟩
  obtain ⟨s, hsf, hsU⟩ := hVL.subcover (fun R : {R // R ∈ U} => Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Ch R)) hW hopen
  let S : Set (Subalgebra L.valuation.integer L.FormField) := Ch '' s
  have hSf : S.Finite := hsf.image Ch
  let l := hSf.toFinset.toList
  have hmemS : ∀ a : Fin l.length, l.get a ∈ S := fun a => by
    have h1 : l.get a ∈ l := List.mem_iff_get.2 ⟨a, rfl⟩
    exact (Set.Finite.mem_toFinset hSf).1 (Finset.mem_toList.1 h1)
  have hA₀le : ∀ A' ∈ S, A₀ ≤ A' := by
    rintro _ ⟨R, -, rfl⟩ x hx
    exact (hBL.mem_local).2 (fun R' hR' => (hCh3 R hR').2.2 hx)
  refine ⟨l.length, fun a => l.get a, fun a => ?_, fun R hR hle => ?_⟩
  · obtain ⟨R, -, hRe⟩ := hmemS a
    have hsub : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (l.get a) ⊆ Y := by rw [← hRe]; exact fun x hx => (hCh3 R hx).1
    have hchart : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart (l.get a) := by rw [← hRe]; exact hCh1 R
    refine ⟨hchart, hA₀le _ (hmemS a), hsub, fun f hf d => ?_⟩
    obtain ⟨c, -, hc⟩ := (hok.pres m hm i).2.1 f trivial d
    refine ⟨c, (hBL.mem_local).2 (fun R' hR' => ?_), hc⟩
    have hR'lvN : R' ∈ levelModel A L 𝔰 := hY.1 (hsub hR')
    have hpa : IsPresentationAt A L R' (m.p i) := Or.inr ⟨m, hm, i, rfl, (hA₀le _ (hmemS a)).trans (le_of_mem_spec_over_integer hR')⟩
    obtain ⟨c', hc', e'⟩ := (hLevelModelStrictStability A L 𝔰 hok hmod).1 R' hR'lvN (m.p i) hpa f (le_of_mem_spec_over_integer hR' hf) d
    have : c = c' := L.incl.injective (hc.trans e'.symm)
    rw [this]; exact hc'
  · have hRU : R ∈ U := ⟨hR, hY.1 hR, hle⟩
    have hmem : R ∈ ⋃ R' : {R // R ∈ U}, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (Ch R') := Set.mem_iUnion.2 ⟨⟨R, hRU⟩, hCh2 ⟨R, hRU⟩⟩
    rw [hsU] at hmem
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨R', hR's, hRR'⟩ := hmem
    have hin : Ch R' ∈ l := Finset.mem_toList.2 ((Set.Finite.mem_toFinset hSf).2 ⟨R', hR's, rfl⟩)
    obtain ⟨a, ha⟩ := List.get_of_mem hin
    refine ⟨a, ?_⟩
    show R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (l.get a)
    rw [ha]; exact hRR'

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
