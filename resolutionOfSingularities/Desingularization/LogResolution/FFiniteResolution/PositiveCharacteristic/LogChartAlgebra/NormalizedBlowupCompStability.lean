import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.NormalizedBlowupChainStability
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IntegralClosureCoefficients
universe u
variable (k : Type u) [Field k]

theorem stableNormalizedBlowupComp_of_powerSeriesMapProperties (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hId : IdealSheafProperties k) (hIc : IntegralClosureProperties k) (hN : NormalizedBlowupProperties k) (hN2 : NormalizedBlowupUniversalProperties k)
    (hCG : ClosureExtensionOfIdeal k) (hBC : NormalizedBlowupCompEqBlowupMul k) (hM : ModelProperties k) (hS : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesMapProperties k) :
    Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.StableNormalizedBlowupComp k := by
  intro K _ _ j F c J c' J' hc hF2 hc'
  have hX := F.var
  have hJ : IsCoherentIdeal F.X J := hc.1.1
  have hW := (hN.var hX hJ).1
  have hJ' : IsCoherentIdeal (normalizedBlowup F.X J) J' := hc'.1.1
  obtain ⟨d₀, hd⟩ := hBC hX hJ hJ'
  obtain ⟨hpull, hnbl⟩ := hd (d₀ + 1) (Nat.le_succ d₀)
  refine ⟨extendFromOpen (normalizedBlowup F.X J) (mulIdeal (powIdeal (pullback F.X J) (d₀ + 1)) J'), d₀ + 1, ⟨?_, ?_⟩, hnbl, hpull⟩
  · have hmod : F.IsNormalizedBlowup (normalizedBlowup F.X J) := hM.isModel_normalizedBlowup (hM.self F).1 hc.1
    have hopen : IsOpenIn (normalizedBlowup F.X J) (normalizedBlowup F.X J) := ⟨subset_rfl, fun R hR => by
      obtain ⟨A, hA, hRA, hsub⟩ := hV.pt hW hR
      exact ⟨A, hA, hRA, hsub⟩⟩
    have hq1 : F.IsAdmissibleIdeal (normalizedBlowup F.X J) (pullback F.X J) := hM.pullbackIdealQuasiCoherent K j F _ _ _ hmod hopen hc.1
    have hq2 := (hM.qops hmod hopen hq1 hc'.1).2.2.1 (d₀ + 1)
    have hq3 := (hM.qops hmod hopen hq2 hc'.1).1
    obtain ⟨h1, -, h3, h4⟩ := hCG hX hW hq3.1
    exact ⟨h1, h4 F.G F.inv (hM.var hmod).2.1 hq3.2.1, fun R hR => by
      rw [hId.pull_self hX F.idl hR]; exact h3 F.π F.idl hq3.2.2 R hR⟩
  · exact stabilizesIdeal_of_normalizedBlowup_chain hB hV hId hIc hN hN2 hS c c' d₀ hJ hc.2 hF2 hc'.2 hpull

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
