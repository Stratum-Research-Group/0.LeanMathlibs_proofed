import Desingularization.LogResolution.HahnFieldEmbeddings.IsometricAutomorphismMoves
import Desingularization.LogResolution.HahnFieldEmbeddings.GenericTupleTranslation
import Desingularization.LogResolution.StableChartRefinement.ChartAtlasPoints
open Set IntermediateField
open scoped NNReal

namespace Desingularization.LogResolution.AdditiveWords.TransformedEmbedding
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.AbsorbingWords.HahnSeriesApproximation Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.AlgebraicClosureMatroid Desingularization.LogResolution.AdditiveWords.GenericTupleMoves Desingularization.AbsorbingWords.GenericFamilyEvaluation
universe u
variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ] {K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {N : ℕ}

theorem isIsometricPoint_of_mem_pointsOver {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (h : P ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K)) : IsIsometricPoint (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) P :=
  fun f => NNReal.eq (by rw [coe_nnnorm]; exact h f)

theorem mem_pointsOver_of_isIsometricPoint {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (h : IsIsometricPoint (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) P) : P ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K) :=
  fun f => by
    have := congrArg NNReal.toReal (h f)
    rw [coe_nnnorm] at this
    exact this

theorem preservesValuation_of_mem_pointsOver {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (h : P ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K)) : PreservesValuation (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) P :=
  fun f => NNReal.eq (by change ‖P f‖ = ‖(f : Desingularization.AbsorbingWords.RealHahnSeries κ)‖; exact h f)

theorem mem_pointsOver_of_preservesValuation {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (h : PreservesValuation (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) P) : P ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K) :=
  fun f => by
    have := congrArg NNReal.toReal (h f)
    exact this

theorem val_mem_pointsOver : (K.val : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K) := fun _ => rfl

theorem act_mem_pointsOver [CompleteSpace (Desingularization.AbsorbingWords.RealHahnSeries κ)] [IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ)] {e : ℕ}
    (ℓ : ParametrizedPointMap k (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) e) {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hP : P ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K))
    {s : Fin e → Desingularization.AbsorbingWords.RealHahnSeries κ} (hs : ∀ l, ‖s l‖ ≤ 1) : ℓ.act P s ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K) :=
  mem_pointsOver_of_isIsometricPoint (PointExtension.isIsometricPoint_act ℓ (isIsometricPoint_of_mem_pointsOver hP) hs)

end Desingularization.LogResolution.AdditiveWords.TransformedEmbedding
