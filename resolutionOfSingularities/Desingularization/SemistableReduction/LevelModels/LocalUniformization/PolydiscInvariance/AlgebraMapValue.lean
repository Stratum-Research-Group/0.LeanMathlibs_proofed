import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.LocalCharts
noncomputable section

universe u

namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls

open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization

variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem FramedSemistableRing.toFun_algebraMap {η : SeminormPoint vk K} (C : FramedSemistableRing η) (c : k) : η.v (algebraMap k K c) = ((vk c : NNReal) : ℝ) := by
  rcases η.triv with h | h
  · exact h c
  · exfalso
    have hmem : algebraMap k K C.ϖ ∈ nonunitsIn C.R := by
      rw [C.maxl]
      exact Submodule.subset_span (Or.inl (Or.inl (Or.inl (Or.inl ⟨C.ϖ, C.ϖlt, rfl⟩))))
    have hlt : η.v (algebraMap k K C.ϖ) < 1 := (C.cen.2 _ hmem.1).2.2 hmem.2
    rw [h C.ϖ C.ϖne] at hlt
    exact lt_irrefl _ hlt

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
