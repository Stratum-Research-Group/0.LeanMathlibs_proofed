import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.WeightedPowerSums
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ScaledBallCarried
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {σ : Type}

theorem mul_mem_nonunitsIn {R : Subalgebra vk.integer K'} {u a : K'} (hu : u ∈ nonunitsIn R) (ha : a ∈ R) : u * a ∈ nonunitsIn R := by
  refine ⟨Subalgebra.mul_mem _ hu.1 ha, fun hU => hu.2 ⟨hu.1, ?_, ?_⟩⟩
  · intro h0; apply hU.2.1; rw [h0, zero_mul]
  · have hu0 : u ≠ 0 := by intro h0; apply hU.2.1; rw [h0, zero_mul]
    have ha0 : a ≠ 0 := by intro h0; apply hU.2.1; rw [h0, mul_zero]
    have : u⁻¹ = a * (u * a)⁻¹ := by field_simp
    rw [this]; exact Subalgebra.mul_mem _ ha hU.2.2

theorem isUnitIn_one (R : Subalgebra vk.integer K') : IsUnitIn R 1 := ⟨Subalgebra.one_mem _, one_ne_zero, by simp⟩

namespace RescaledExtensionHypotheses
variable {q : PowerSeriesHom vk K σ} {Sg : Set K} {θ : K} {g : Polynomial K} {h h' : K} {s : Finset K}
  {m N : ℕ} {i : K →ₐ[k] K'} {v : K'} {ψ : PowerSeriesHom vk K' σ} (Cx : RescaledExtensionHypotheses q Sg θ g h h' s m N i v ψ)
include Cx

theorem one_le_relationDegree : 1 ≤ (taylorMoved q θ (Polynomial.eval θ (Polynomial.derivative g)) g).natDegree := by
  rw [taylorMoved, Polynomial.natDegree_taylor, Polynomial.natDegree_map_eq_of_injective (RingHom.injective _)]
  by_contra hc
  have h1 : g = 1 := (Polynomial.Monic.natDegree_eq_zero Cx.D.chartGerm).1 (by omega)
  have := Cx.D.gθ
  rw [h1, Polynomial.eval_one] at this
  exact one_ne_zero this

theorem scaledDisplacement_mem_mvPowerSeriesCoeffsIn : scaledDisplacement i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N)) (rootDisplacement q θ (Polynomial.eval θ (Polynomial.derivative g))) ∈ mvPowerSeriesCoeffsIn (Algebra.adjoin vk.integer (i '' (Algebra.adjoin vk.integer (s : Set K) : Set K) ∪ {v / i h ^ N})) σ :=
  Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ScaledBallCarried.scaledDisplacement_mem_mvPowerSeriesCoeffsIn i (le_trans (Subalgebra.map_mono Cx.adjoin_insert_le_adjoin) Cx.map_adjoin_le_adjoin_image_union) Cx.scale_mem Cx.rootDisplacement_mem_and_taylorMoved_eval_eq_zero.1

theorem constantCoeff_scaledDisplacement : constantCoeff (scaledDisplacement i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N)) (rootDisplacement q θ (Polynomial.eval θ (Polynomial.derivative g)))) = 0 := Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ScaledBallCarried.constantCoeff_scaledDisplacement _ _ _ Cx.rootDisplacement_mem_and_taylorMoved_eval_eq_zero.2.1

theorem weightedPowerSum_mem_mvPowerSeriesCoeffsIn : weightedPowerSum (RescaledExtensionHypotheses.clearedCoeff Cx) (scaledDisplacement i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N)) (rootDisplacement q θ (Polynomial.eval θ (Polynomial.derivative g)))) (taylorMoved q θ (Polynomial.eval θ (Polynomial.derivative g)) g).natDegree ∈ mvPowerSeriesCoeffsIn (Algebra.adjoin vk.integer (i '' (Algebra.adjoin vk.integer (s : Set K) : Set K) ∪ {v / i h ^ N})) σ :=
  Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _ (Cx.clearedCoeff_mem_mvPowerSeriesCoeffsIn _) (Subalgebra.pow_mem _ Cx.scaledDisplacement_mem_mvPowerSeriesCoeffsIn _)

theorem scaledDisplacement_mul_weightedPowerSum : scaledDisplacement i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N)) (rootDisplacement q θ (Polynomial.eval θ (Polynomial.derivative g))) * weightedPowerSum (RescaledExtensionHypotheses.clearedCoeff Cx) (scaledDisplacement i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N)) (rootDisplacement q θ (Polynomial.eval θ (Polynomial.derivative g)))) (taylorMoved q θ (Polynomial.eval θ (Polynomial.derivative g)) g).natDegree = -RescaledExtensionHypotheses.clearedCoeff Cx 0 := mul_weightedPowerSum_eq_neg_of_sum_eq_zero _ _ _ Cx.sum_clearedCoeff_mul_scaledDisplacement_pow_eq_zero

theorem constantCoeff_weightedPowerSum : constantCoeff (weightedPowerSum (RescaledExtensionHypotheses.clearedCoeff Cx) (scaledDisplacement i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N)) (rootDisplacement q θ (Polynomial.eval θ (Polynomial.derivative g)))) (taylorMoved q θ (Polynomial.eval θ (Polynomial.derivative g)) g).natDegree) = 1 :=
  map_weightedPowerSum _ _ _ _ Cx.one_le_relationDegree Cx.constantCoeff_clearedCoeff_one Cx.constantCoeff_scaledDisplacement

theorem constantCoeff_derivative_monicRelation_eval : constantCoeff ((Polynomial.derivative (monicRelation (RescaledExtensionHypotheses.clearedCoeff Cx) (taylorMoved q θ (Polynomial.eval θ (Polynomial.derivative g)) g).natDegree)).eval (weightedPowerSum (RescaledExtensionHypotheses.clearedCoeff Cx) (scaledDisplacement i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N)) (rootDisplacement q θ (Polynomial.eval θ (Polynomial.derivative g)))) (taylorMoved q θ (Polynomial.eval θ (Polynomial.derivative g)) g).natDegree)) = 1 :=
  map_derivative_monicRelation_eval_eq_one _ _ _ _ Cx.one_le_relationDegree Cx.constantCoeff_clearedCoeff_zero Cx.constantCoeff_clearedCoeff_one Cx.constantCoeff_scaledDisplacement

theorem hasCoeffsIn_nonunitsIn_weightedPowerSum_sub {R' : Subalgebra vk.integer K'} (hSR : Algebra.adjoin vk.integer (i '' (Algebra.adjoin vk.integer (s : Set K) : Set K) ∪ {v / i h ^ N}) ≤ R') (hu : v / i h ^ N ∈ nonunitsIn R') :
    HasCoeffsIn (nonunitsIn R') (1 * weightedPowerSum (RescaledExtensionHypotheses.clearedCoeff Cx) (scaledDisplacement i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N)) (rootDisplacement q θ (Polynomial.eval θ (Polynomial.derivative g)))) (taylorMoved q θ (Polynomial.eval θ (Polynomial.derivative g)) g).natDegree - RescaledExtensionHypotheses.clearedCoeff Cx 1) := by
  intro d
  rw [one_mul, weightedPowerSum_sub _ _ _ Cx.one_le_relationDegree, map_sum]
  have : IsMulOfMem (Algebra.adjoin vk.integer (i '' (Algebra.adjoin vk.integer (s : Set K) : Set K) ∪ {v / i h ^ N})) (v / i h ^ N) (∑ j ∈ Finset.range ((taylorMoved q θ (Polynomial.eval θ (Polynomial.derivative g)) g).natDegree - 1), coeff d (RescaledExtensionHypotheses.clearedCoeff Cx (j + 2) * (scaledDisplacement i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N)) (rootDisplacement q θ (Polynomial.eval θ (Polynomial.derivative g)))) ^ (j + 1))) :=
    isMulOfMem_sum _ _ fun j _ => isMulOfMem_coeff_mul_of_mem_mvPowerSeriesCoeffsIn (Cx.isMulOfMem_coeff_clearedCoeff_of_two_le (j + 2) (by omega)) (Subalgebra.pow_mem _ Cx.scaledDisplacement_mem_mvPowerSeriesCoeffsIn _) d
  obtain ⟨a, ha, hae⟩ := this
  rw [hae]
  exact mul_mem_nonunitsIn hu (hSR ha)

end RescaledExtensionHypotheses

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ScaledBallCarried
