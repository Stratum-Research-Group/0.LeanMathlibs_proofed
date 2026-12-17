import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.GaussTupleAffineShift
import Desingularization.HahnEmbedding.HahnSeriesAlgClosed
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords
namespace DominatingCharts

theorem additiveSystemValue_eq_characterEval {κ : Type u} [NormedField κ] (p : ℕ) {e : ℕ} (χ : Fin e ⊕ Fin e → Polynomial κ)
    (z : Fin e ⊕ Fin e → κ) : additiveSystemValue p χ id (z ∘ Sum.inl) (z ∘ Sum.inr) = Desingularization.AbsorbingWords.characterEval p χ z := by
  simp only [additiveSystemValue, Desingularization.AbsorbingWords.characterEval, Desingularization.AbsorbingWords.additivePolyEval, Sum.elim_comp_inl_inr, id]

end DominatingCharts
end Desingularization.LogResolution.PushedBall
