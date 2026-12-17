import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeAdmissiblePullback
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubePreservesGood
universe u

variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem cubePreservesGood (hP : CubePullbackIdeals vk) (hN : CubeBlowupLiesOverBlowup vk) (hG : CubeOverGoodPointIsGood vk) (hF : CubeRestrictionOfPoints vk) (hI : IdealSheafProperties vk) (hM : ModelProperties vk)
    (hB : NormalizedBlowupProperties vk) : CubePreservesGood vk := by
  intro A B i ι _ v N hc s hs u hu w hw hgd
  obtain ⟨y, ⟨hy, hwy⟩, hgy⟩ := hgd
  have hq := isAdmissibleIdeal_pullbackIdeal hP hI hc hs
  obtain ⟨y', ⟨hy', huy'⟩, -⟩ := hM.centre (F := B.F) (W := normalizedBlowup B.F.X (pullbackIdeal i A.variety s)) ⟨_, hq, rfl⟩ hu
  obtain ⟨w', -, hw', -, -, hdom⟩ := hF A B i ι v N hc u hu
  obtain rfl : w' = w := eq_of_isRestriction i hw' hw
  have hyy' : Dominates y' (y.map (i.restrictScalars vk.integer)) :=
    hdom s hs y y' ⟨hy, hwy⟩ ⟨hy', huy'⟩
  have hy'm : y' ∈ normalizedBlowup (cubeModelSpace i A.F.X A.F.π v N) (pullbackIdeal i A.F.X s) := by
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
  have hπ' : pullback B.F.X B.F.π y' = span y' {i g} := by
    rw [pullback_congr hc.X_eq hc.π_eq y', hpullJ A.F.π, hπg]
    exact span_image_span_singleton i hyy'.1 g
  exact hG i ι v N y (pullback A.F.X A.F.π) g (pullback B.F.X B.F.π) (isCubeVariables_of_isCube hc) hpt hg hg0 hπg hgy y'
    hspec hyy' hπ'

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
