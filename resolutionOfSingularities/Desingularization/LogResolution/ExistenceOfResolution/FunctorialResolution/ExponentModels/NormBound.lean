import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetupChartPoint.RootedSetupChartPoints
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExponentModels.NormBound

universe u

section

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExponentModels.uNorm_le_one {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
    (ξ x : WittVector p O) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ x ≤ 1 := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm
  have hmem : (1 : NNReal) ∈ (fun c => Vp.v c) '' {c : O | x ∈ Ideal.span
      ({WittVector.teichmuller p c, ξ} : Set (WittVector p O))} := by
    refine ⟨1, ?_, by simp⟩
    have h1 : (1 : WittVector p O) ∈ Ideal.span
        ({WittVector.teichmuller p (1 : O), ξ} : Set (WittVector p O)) := by
      apply Ideal.subset_span
      left
      simp
    simp only [Set.mem_ofPred_eq]
    rw [(Ideal.eq_top_iff_one _).2 h1]
    trivial
  exact csInf_le (OrderBot.bddBelow _) hmem

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExponentModels.NormBound
