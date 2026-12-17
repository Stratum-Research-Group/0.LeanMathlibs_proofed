import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.GaussTupleAffineShift
import Desingularization.HahnEmbedding.HahnSeriesAlgClosed
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.EquivariantActions Desingularization.AbsorbingWords
namespace DominatingCharts

theorem evalAdditiveSystem_eq_characterEval {κ : Type u} [NormedField κ] (p : ℕ) {e : ℕ} (χ : Fin e ⊕ Fin e → Polynomial κ)
    (z : Fin e ⊕ Fin e → κ) : evalAdditiveSystem p χ id (z ∘ Sum.inl) (z ∘ Sum.inr) = Desingularization.AbsorbingWords.characterEval p χ z := by
  simp only [evalAdditiveSystem, Desingularization.AbsorbingWords.characterEval, Desingularization.AbsorbingWords.additivePolyEval, Sum.elim_comp_inl_inr, id]

end DominatingCharts
end Desingularization.SemistableReduction.FormalFlows
