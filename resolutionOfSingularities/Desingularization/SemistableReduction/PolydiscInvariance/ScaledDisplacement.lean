import Desingularization.SemistableReduction.PolydiscInvariance.WeightedPowerSums
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.ScaledBallCarried
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {σ : Type}

theorem mul_mem_nonUnits {R : Subalgebra k K'} {u a : K'} (hu : u ∈ Desingularization.LogRegularModels.nonUnits R) (ha : a ∈ R) : u * a ∈ Desingularization.LogRegularModels.nonUnits R := by
  refine ⟨Subalgebra.mul_mem _ hu.1 ha, fun hU => hu.2 ⟨hu.1, ?_, ?_⟩⟩
  · intro h0; apply hU.2.1; rw [h0, zero_mul]
  · have hu0 : u ≠ 0 := by intro h0; apply hU.2.1; rw [h0, zero_mul]
    have ha0 : a ≠ 0 := by intro h0; apply hU.2.1; rw [h0, mul_zero]
    have : u⁻¹ = a * (u * a)⁻¹ := by field_simp
    rw [this]; exact Subalgebra.mul_mem _ ha hU.2.2

theorem isUnitIn_one (R : Subalgebra k K') : Desingularization.LogRegularModels.IsUnitIn R 1 := ⟨Subalgebra.one_mem _, one_ne_zero, by simp⟩

namespace SimpleRootRescaleData
variable {q : SeriesAlgHom k K σ} {x : σ → K} {ε : σ → Bool} {θ : K} {g : Polynomial K} {h h' : K} {s : Finset K}
  {m N : ℕ} {i : K →ₐ[k] K'} {v : K'} {ψ : SeriesAlgHom k K' σ} (Cx : SimpleRootRescaleData q x ε θ g h h' s m N i v ψ)
include Cx

theorem one_le_equationDegree : 1 ≤ (taylorAtRoot q θ (Polynomial.eval θ (Polynomial.derivative g)) g).natDegree := by
  rw [taylorAtRoot, Polynomial.natDegree_taylor, Polynomial.natDegree_map_eq_of_injective (RingHom.injective _)]
  by_contra hc
  have h1 : g = 1 := (Polynomial.Monic.natDegree_eq_zero Cx.D.chartGerm).1 (by omega)
  have := Cx.D.gθ
  rw [h1, Polynomial.eval_one] at this
  exact one_ne_zero this

theorem scaledDisplacement_mem_mvPowerSeriesCoeffIn : scaledCoeffs i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))
      (rootDisplacement q θ (Polynomial.eval θ (Polynomial.derivative g))) ∈
    mvPowerSeriesCoeffIn (Algebra.adjoin k (i '' (Algebra.adjoin k (s : Set K) : Set K) ∪ {v / i h ^ N})) σ :=
  scaledCoeffs_mem_mvPowerSeriesCoeffIn i (le_trans (Subalgebra.map_mono Cx.adjoin_root_le_adjoin) Cx.map_adjoin_le) Cx.scale_mem Cx.rootDisplacement_spec.1

theorem constantCoeff_scaledDisplacement : constantCoeff (scaledCoeffs i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))
      (rootDisplacement q θ (Polynomial.eval θ (Polynomial.derivative g)))) = 0 :=
  constantCoeff_scaledCoeffs _ _ _ Cx.rootDisplacement_spec.2.1

theorem weightedPowerSum_mem_mvPowerSeriesCoeffIn : weightedPowerSum (equationCoeff i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))
      (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N) * i (Polynomial.eval θ (Polynomial.derivative g)))
      (i (Polynomial.eval θ (Polynomial.derivative g)))
      (taylorAtRoot q θ (Polynomial.eval θ (Polynomial.derivative g)) g))
    (scaledCoeffs i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))
      (rootDisplacement q θ (Polynomial.eval θ (Polynomial.derivative g))))
    (taylorAtRoot q θ (Polynomial.eval θ (Polynomial.derivative g)) g).natDegree ∈
    mvPowerSeriesCoeffIn (Algebra.adjoin k (i '' (Algebra.adjoin k (s : Set K) : Set K) ∪ {v / i h ^ N})) σ :=
  Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _ (Cx.equationCoeff_mem_mvPowerSeriesCoeffIn _) (Subalgebra.pow_mem _ Cx.scaledDisplacement_mem_mvPowerSeriesCoeffIn _)

theorem scaledDisplacement_mul_weightedPowerSum : scaledCoeffs i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))
      (rootDisplacement q θ (Polynomial.eval θ (Polynomial.derivative g))) *
    weightedPowerSum (equationCoeff i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))
      (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N) * i (Polynomial.eval θ (Polynomial.derivative g)))
      (i (Polynomial.eval θ (Polynomial.derivative g)))
      (taylorAtRoot q θ (Polynomial.eval θ (Polynomial.derivative g)) g))
    (scaledCoeffs i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))
      (rootDisplacement q θ (Polynomial.eval θ (Polynomial.derivative g))))
    (taylorAtRoot q θ (Polynomial.eval θ (Polynomial.derivative g)) g).natDegree =
    -(equationCoeff i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))
      (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N) * i (Polynomial.eval θ (Polynomial.derivative g)))
      (i (Polynomial.eval θ (Polynomial.derivative g)))
      (taylorAtRoot q θ (Polynomial.eval θ (Polynomial.derivative g)) g)) 0 :=
  mul_weightedPowerSum_eq_neg_of_sum_eq_zero _ _ _ Cx.sum_equationCoeff_mul_scaledCoeffs_pow_eq_zero

theorem constantCoeff_weightedPowerSum : constantCoeff (weightedPowerSum (equationCoeff i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))
      (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N) * i (Polynomial.eval θ (Polynomial.derivative g)))
      (i (Polynomial.eval θ (Polynomial.derivative g)))
      (taylorAtRoot q θ (Polynomial.eval θ (Polynomial.derivative g)) g))
    (scaledCoeffs i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))
      (rootDisplacement q θ (Polynomial.eval θ (Polynomial.derivative g))))
    (taylorAtRoot q θ (Polynomial.eval θ (Polynomial.derivative g)) g).natDegree) = 1 :=
  map_weightedPowerSum _ _ _ _ Cx.one_le_equationDegree Cx.constantCoeff_equationCoeff_one Cx.constantCoeff_scaledDisplacement

theorem constantCoeff_derivative_monicEquation_eval : constantCoeff ((Polynomial.derivative (monicEquation (equationCoeff i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))
      (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N) * i (Polynomial.eval θ (Polynomial.derivative g)))
      (i (Polynomial.eval θ (Polynomial.derivative g)))
      (taylorAtRoot q θ (Polynomial.eval θ (Polynomial.derivative g)) g))
    (taylorAtRoot q θ (Polynomial.eval θ (Polynomial.derivative g)) g).natDegree)).eval
    (weightedPowerSum (equationCoeff i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))
      (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N) * i (Polynomial.eval θ (Polynomial.derivative g)))
      (i (Polynomial.eval θ (Polynomial.derivative g)))
      (taylorAtRoot q θ (Polynomial.eval θ (Polynomial.derivative g)) g))
    (scaledCoeffs i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))
      (rootDisplacement q θ (Polynomial.eval θ (Polynomial.derivative g))))
    (taylorAtRoot q θ (Polynomial.eval θ (Polynomial.derivative g)) g).natDegree)) = 1 :=
  map_derivative_monicEquation_eval_weightedPowerSum _ _ _ _ Cx.one_le_equationDegree Cx.constantCoeff_equationCoeff_zero Cx.constantCoeff_equationCoeff_one Cx.constantCoeff_scaledDisplacement

theorem hasCoeffsIn_nonUnits_weightedPowerSum_sub {R' : Subalgebra k K'}
    (hSR : Algebra.adjoin k (i '' (Algebra.adjoin k (s : Set K) : Set K) ∪ {v / i h ^ N}) ≤ R')
    (hu : v / i h ^ N ∈ Desingularization.LogRegularModels.nonUnits R') :
    HasCoeffsIn (Desingularization.LogRegularModels.nonUnits R') (1 * weightedPowerSum (equationCoeff i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))
      (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N) * i (Polynomial.eval θ (Polynomial.derivative g)))
      (i (Polynomial.eval θ (Polynomial.derivative g)))
      (taylorAtRoot q θ (Polynomial.eval θ (Polynomial.derivative g)) g))
    (scaledCoeffs i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))
      (rootDisplacement q θ (Polynomial.eval θ (Polynomial.derivative g))))
    (taylorAtRoot q θ (Polynomial.eval θ (Polynomial.derivative g)) g).natDegree -
    (equationCoeff i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))
      (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N) * i (Polynomial.eval θ (Polynomial.derivative g)))
      (i (Polynomial.eval θ (Polynomial.derivative g)))
      (taylorAtRoot q θ (Polynomial.eval θ (Polynomial.derivative g)) g)) 1) := by
  intro d
  rw [one_mul, weightedPowerSum_sub _ _ _ Cx.one_le_equationDegree, map_sum]
  have : IsMulOfMem (Algebra.adjoin k (i '' (Algebra.adjoin k (s : Set K) : Set K) ∪ {v / i h ^ N}))
      (v / i h ^ N)
      (∑ j ∈ Finset.range ((taylorAtRoot q θ (Polynomial.eval θ (Polynomial.derivative g)) g).natDegree - 1),
        coeff d ((equationCoeff i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))
          (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N) * i (Polynomial.eval θ (Polynomial.derivative g)))
          (i (Polynomial.eval θ (Polynomial.derivative g)))
          (taylorAtRoot q θ (Polynomial.eval θ (Polynomial.derivative g)) g)) (j + 2) *
          (scaledCoeffs i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))
            (rootDisplacement q θ (Polynomial.eval θ (Polynomial.derivative g)))) ^ (j + 1))) :=
    isMulOfMem_sum _ _ fun j _ => isMulOfMem_coeff_mul_of_mem_mvPowerSeriesCoeffIn (Cx.isMulOfMem_coeff_equationCoeff_of_two_le (j + 2) (by omega)) (Subalgebra.pow_mem _ Cx.scaledDisplacement_mem_mvPowerSeriesCoeffIn _) d
  obtain ⟨a, ha, hae⟩ := this
  rw [hae]
  exact mul_mem_nonUnits hu (hSR ha)

end SimpleRootRescaleData

end Desingularization.SemistableReduction.CubeTranslations.ScaledBallCarried
