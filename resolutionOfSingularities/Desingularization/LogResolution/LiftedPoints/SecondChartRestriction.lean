import Desingularization.LogResolution.StableChartRefinement.CenterSubalgebraAdjoinNorms
import Desingularization.LogResolution.StableChartRefinement.BallPoints
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords.SecondChartRestriction
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem isCentredPoint_val_secondChart_of_isGaussTuple (hGK : IsGaussTuple (normValuation Ω) K.val a 1) : IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) X.C₂.x (centerSubalgebraSupAdjoin X.C₂ a).val := by
  refine ⟨fun f => ⟨?_, fun h => ?_⟩, fun i f hf => ?_⟩
  · exact SecondChartExtension.norm_le_one_of_mem_centerSubalgebraAdjoin X.C₂ hGK f
  · rw [Subalgebra.coe_val]
    exact h
  · rw [Subalgebra.coe_val, hf]

theorem val_comp_inclusion_centerSubalgebraAdjoin : (centerSubalgebraSupAdjoin X.C₂ a).val.comp (Subalgebra.inclusion (SecondChartExtension.centerSubalgebraAdjoin_firstChart_le_secondChart X)) = (centerSubalgebraSupAdjoin X.C₁ a).val := by
  ext f
  rw [AlgHom.comp_apply, Subalgebra.coe_val, Subalgebra.coe_val, Subalgebra.coe_inclusion]

theorem isRestrictionSecondChart_val_firstChart (hGK : IsGaussTuple (normValuation Ω) K.val a 1) : SecondChartExtension.IsRestrictionSecondChart X (centerSubalgebraSupAdjoin X.C₁ a).val :=
  ⟨SecondChartExtension.centerSubalgebraAdjoin_firstChart_le_secondChart X, (centerSubalgebraSupAdjoin X.C₂ a).val, isCentredPoint_val_secondChart_of_isGaussTuple hGK, val_comp_inclusion_centerSubalgebraAdjoin⟩

end Desingularization.LogResolution.AdditiveWords.SecondChartRestriction
