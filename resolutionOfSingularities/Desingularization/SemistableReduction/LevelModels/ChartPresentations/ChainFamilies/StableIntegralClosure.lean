import Desingularization.SemistableReduction.SeriesFamilies.GaussPointSeparation
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.ChainFamilies.StableChains
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChartFamily
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChainLifting
import Desingularization.SemistableReduction.Patching.SncChartsAndGluing
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.GlobalPresentations.LogBlowupsAndTaylorIdeals
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.CentersOnNormalizedBlowups.SemistableReductionHypotheses
open MvPowerSeries
namespace Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability.StableIntegralClosure
open Desingularization.SemistableReduction Desingularization
open Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallFamilies.GaussCenters
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
open Desingularization.SemistableReduction.BlowupFamilies.PresentationChain
open Desingularization.SemistableReduction.BirationalAlgebra
universe u

variable (k : Type u) [Field k]

theorem stableIntegralClosureAndExtension_of_stabilityProperties (hV : NormalVarietyProperties k) (hC : ChainFamilyProperties k) (hM : NormalizedBlowupModelProperties k) (hIc : IntegralClosureProperties k) (hS : StabilityProperties k) :
    PresentationChain.StableIntegralClosureAndExtension k := by
  intro K _ _ j F W V c hW ho hI
  have hMv := hM.var hW
  by_cases hne : V.Nonempty
  · obtain ⟨R0, hR0⟩ := hne
    have hVv := hV.openVar K V W hMv.1 ho ⟨R0, hR0⟩
    refine ⟨?_, ?_⟩
    · intro J hst
      have hinv : IsStable c V J := ⟨hst.1.1, hst.1.2.1, hst.2⟩
      have hE := (hC.isEquivariant_and_blowup_of_isStable c hVv hI hinv).1
      have hsi := (hS.icl_rad c hVv hI hE hinv).1
      have h2 := (hS.sinv c hVv hI).mp hsi
      exact ⟨⟨(hM.qops hW ho hst.1 hst.1).2.2.2.1, h2.1.2.2⟩, h2.2⟩
    · intro V' J hoV' hne' hI' hQ hstr
      obtain ⟨R1, hR1⟩ := hne'
      have hV'v := hV.openVar K V' V hVv hoV' ⟨R1, hR1⟩
      have hsi' : IsStrictlyStable c V' J := (hS.sinv c hV'v hI').mpr ⟨⟨hQ.1, hQ.2.1, fun m hm R hR p hp f hf d =>
        (hIc.span (R := R) (I := J R)).2.2.1 (subset_span _ _ (hstr m hm R hR p hp f hf d))⟩, hstr⟩
      exact ((hS.sinv c hVv hI).mp (hS.close c hVv hI hV'v hsi')).2
  · have hV0 : ∀ R, R ∉ V := fun R hR => hne ⟨R, hR⟩
    refine ⟨?_, ?_⟩
    · intro J hst
      exact ⟨⟨(hM.qops hW ho hst.1 hst.1).2.2.2.1, fun m _ R hR => absurd hR (hV0 R)⟩,
        fun m _ R hR => absurd hR (hV0 R)⟩
    · intro V' J hoV' hne'
      obtain ⟨R1, hR1⟩ := hne'
      exact absurd (hoV'.1 hR1) (hV0 R1)

end Desingularization.SemistableReduction.BlowupFamilies.ChainFamilyStability.StableIntegralClosure
