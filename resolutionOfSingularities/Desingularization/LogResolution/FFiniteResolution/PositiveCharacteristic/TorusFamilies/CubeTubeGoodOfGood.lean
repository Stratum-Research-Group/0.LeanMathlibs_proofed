import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubePullbackIdealAdmissible
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeTubeGoodOfGood
universe u

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem cubeTubeGoodOfGood_of_cubePointGoodOfGood (hP : CubePullbackIdeals k) (hN : CubeBlowupLiesOver k) (hG : CubePointGoodOfGood k) (hF : CubePointRestriction k) (hI : IdealSheafProperties k) (hM : ModelProperties k)
    (hB : NormalizedBlowupProperties k) : CubeTubeGoodOfGood k := by
  intro A B i ι _ v N hc s hs u hu w hw hgd
  obtain ⟨y, ⟨hy, hwy⟩, hgy⟩ := hgd
  have hq := isAdmissibleIdeal_pullbackIdeal hP hI hc hs
  obtain ⟨y', ⟨hy', huy'⟩, -⟩ := hM.centre (F := B.F) (W := normalizedBlowup B.F.X (pullbackIdeal i A.space s)) ⟨_, hq, rfl⟩ hu
  obtain ⟨w', -, hw', -, -, hdom⟩ := hF A B i ι v N hc u hu
  obtain rfl : w' = w := eq_of_isRestriction i hw' hw
  have hyy' : Dominates y' (y.map i) := hdom s hs y y' ⟨hy, hwy⟩ ⟨hy', huy'⟩
  have hy'm : y' ∈ normalizedBlowup (monomialCube i A.F.X A.F.π v N) (pullbackIdeal i A.F.X s) := by
    rw [← hc.X_eq]
    exact hy'
  obtain ⟨y₁, hy₁, -, huniq, ⟨g, hg, hg0, hπg, hspec⟩, hpullJ⟩ :=
    hN i ι v N A.F (isCubeVariables_of_isCube hc) A.pp s hs y' hy'm
  obtain rfl : y = y₁ := huniq y hy hyy'
  refine ⟨y', ⟨hy', huy'⟩, ?_⟩
  have hpt : IsPoint y := by
    obtain ⟨⟨S, -, -, hS, hW⟩, -⟩ := (hB.var A.F.var hs.1).1
    have hy2 := hy
    rw [hW, Set.mem_iUnion₂] at hy2
    obtain ⟨C, hC, hyC⟩ := hy2
    exact ⟨C, hS C hC, hyC⟩
  have hπ' : pullback B.F.X B.F.π y' = spanIn y' {i g} := by
    rw [pullback_congr hc.X_eq hc.π_eq y', hpullJ A.F.π, hπg]
    exact spanIn_image_spanIn_singleton i hyy'.1 g
  exact hG i ι v N y (pullback A.F.X A.F.π) g (pullback B.F.X B.F.π) (isCubeVariables_of_isCube hc) hpt hg hg0 hπg hgy y' hspec hyy' hπ'

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
