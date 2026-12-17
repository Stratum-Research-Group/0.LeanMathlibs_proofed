import Desingularization.SemistableReduction.LogChartAlgebra.BlowupCompositionStability
import Desingularization.FunctorialResolution.BlockChains.LogChartAlgebra.BlowupStabilityCriterion
namespace Desingularization.SemistableReduction.BirationalAlgebra
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra.BlowupOfBlowup
universe u
variable (k : Type u) [Field k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BirationalAlgebra.blowupCompositionStable (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hId : CoherentIdealProperties k) (hIc : IntegralClosureProperties k) (hN : NormalizedBlowupChartDescription k) (hN2 : NormalizedBlowupProperties k)
    (hCG : ClosureExtensionProperties k) (hBC : NormalizedBlowupComp k) (hM : NormalizedBlowupModelProperties k) (hS : Desingularization.SemistableReduction.BallFamilies.CoeffSpanProperties k) :
    _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.BlowupCompositionStable k := by
  intro K _ _ j F c J c' J' hc hF2 hc'
  have hX := F.var
  have hJ : Desingularization.LogRegularModels.IsCoherentIdeal F.X J := hc.1.1
  have hW := (hN.var hX hJ).1
  have hJ' : Desingularization.LogRegularModels.IsCoherentIdeal (Desingularization.LogRegularModels.normalizedBlowup F.X J) J' := hc'.1.1
  obtain ⟨d₀, hd⟩ := hBC hX hJ hJ'
  obtain ⟨hpull, hnbl⟩ := hd (d₀ + 1) (Nat.le_succ d₀)
  refine ⟨Desingularization.LogRegularModels.extendByClosure (Desingularization.LogRegularModels.normalizedBlowup F.X J) (mulIdeal (powIdeal (Desingularization.LogRegularModels.pullback F.X J) (d₀ + 1)) J'), d₀ + 1, ⟨?_, ?_⟩, hnbl, hpull⟩
  · have hmod : F.IsNormalizedBlowupModel (Desingularization.LogRegularModels.normalizedBlowup F.X J) := hM.isModel_blowup (hM.self F).1 hc.1
    have hopen : Desingularization.LogRegularModels.IsOpenSubspace (Desingularization.LogRegularModels.normalizedBlowup F.X J) (Desingularization.LogRegularModels.normalizedBlowup F.X J) := ⟨subset_rfl, fun R hR => by
      obtain ⟨A, hA, hRA, hsub⟩ := hV.pt hW hR
      exact ⟨A, hA, hRA, hsub⟩⟩
    have hq1 : F.IsAdmissibleIdeal (Desingularization.LogRegularModels.normalizedBlowup F.X J) (Desingularization.LogRegularModels.pullback F.X J) := hM.pullbackIdealQuasiCoherent K j F _ _ _ hmod hopen hc.1
    have hq2 := (hM.qops hmod hopen hq1 hc'.1).2.2.1 (d₀ + 1)
    have hq3 := (hM.qops hmod hopen hq2 hc'.1).1
    obtain ⟨h1, -, h3, h4⟩ := hCG hX hW hq3.1
    exact ⟨h1, h4 F.G F.inv (hM.var hmod).2.1 hq3.2.1, fun R hR => by
      rw [hId.pull_self hX F.idl hR]
      exact h3 F.π F.idl hq3.2.2 R hR⟩
  · exact _root_.Desingularization.FunctorialResolution.BlockChains.BirationalAlgebra.BlowupOfBlowup.isStable_of_pull_eq_mulIdeal_powIdeal hB hV hId hIc hN hN2 hS c c' d₀ hJ hc.2 hF2 hc'.2 hpull

end Desingularization.SemistableReduction.BirationalAlgebra
