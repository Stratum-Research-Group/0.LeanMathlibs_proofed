import Desingularization.SemistableReduction.SeriesFamilies.CubeGoodnessPullback
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.CubeVariablesPullback
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies.CubeGoodnessPullback
universe u

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.cubeGoodnessPullback (hP : CubePullbackIdeals k) (hN : CubeBlowupLiesOverBlowup k) (hG : CubeGoodOfGood k) (hF : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeRestrictionOfPoints k) (hI : CoherentIdealProperties k) (hM : NormalizedBlowupModelProperties k)
    (hB : NormalizedBlowupChartDescription k) : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeGoodnessPullback k := by
  intro A B i ι _ v N hc s hs u hu w hw hgd
  obtain ⟨y, ⟨hy, hwy⟩, hgy⟩ := hgd
  have hq := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeGoodnessPullback.frameIdeal_pullAlong_of_isCube hP hI hc hs
  obtain ⟨y', ⟨hy', huy'⟩, -⟩ := hM.centre (F := B.F) (W := Desingularization.LogRegularModels.normalizedBlowup B.F.X (pullAlong i A.space s)) ⟨_, hq, rfl⟩ hu
  obtain ⟨w', -, hw', -, -, hdom⟩ := hF A B i ι v N hc u hu
  obtain rfl : w' = w := isRestriction_unique i hw' hw
  have hyy' : Desingularization.LogRegularModels.Dominates y' (y.map i) := hdom s hs y y' ⟨hy, hwy⟩ ⟨hy', huy'⟩
  have hy'm : y' ∈ Desingularization.LogRegularModels.normalizedBlowup (cubeExtensionSpace i A.F.X A.F.π v N) (pullAlong i A.F.X s) := by
    rw [← hc.X_eq]
    exact hy'
  obtain ⟨y₁, hy₁, -, huniq, ⟨g, hg, hg0, hπg, hspec⟩, hpullJ⟩ :=
    hN i ι v N A.F (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeGoodnessPullback.isCubeVariables_of_isCube hc) A.pp s hs y' hy'm
  obtain rfl : y = y₁ := huniq y hy hyy'
  refine ⟨y', ⟨hy', huy'⟩, ?_⟩
  have hpt : IsPoint y := by
    obtain ⟨⟨S, -, -, hS, hW⟩, -⟩ := (hB.var A.F.var hs.1).1
    have hy2 := hy
    rw [hW, Set.mem_iUnion₂] at hy2
    obtain ⟨C, hC, hyC⟩ := hy2
    exact ⟨C, hS C hC, hyC⟩
  have hπ' : Desingularization.LogRegularModels.pullback B.F.X B.F.π y' = Desingularization.LogRegularModels.spanIn y' {i g} := by
    rw [pull_congr hc.X_eq hc.π_eq y', hpullJ A.F.π, hπg]
    exact spanIn_image_spanIn_singleton i hyy'.1 g
  exact hG i ι v N y (Desingularization.LogRegularModels.pullback A.F.X A.F.π) g (Desingularization.LogRegularModels.pullback B.F.X B.F.π) (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeGoodnessPullback.isCubeVariables_of_isCube hc) hpt hg hg0 hπg hgy y' hspec hyy' hπ'

end Desingularization.SemistableReduction.BallFamilies
