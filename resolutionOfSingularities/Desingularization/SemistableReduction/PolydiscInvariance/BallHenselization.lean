import Desingularization.SemistableReduction.PolydiscInvariance.UnitDenominatorQuotients
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.ScaledBallCarried
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {σ : Type}

namespace SimpleRootRescaleData
variable {q : SeriesAlgHom k K σ} {x : σ → K} {ε : σ → Bool} {θ : K} {g : Polynomial K} {h h' : K} {s : Finset K}
  {m N : ℕ} {i : K →ₐ[k] K'} {v : K'} {ψ : SeriesAlgHom k K' σ} (Cx : SimpleRootRescaleData q x ε θ g h h' s m N i v ψ)
include Cx

theorem inHenselization (R' : Subalgebra k K')
    (hSR : Algebra.adjoin k (i '' (Algebra.adjoin k (s : Set K) : Set K) ∪ {v / i h ^ N}) ≤ R')
    (hu : v / i h ^ N ∈ Desingularization.LogRegularModels.nonUnits R') :
    InHenselization R' (Algebra.adjoin k (i '' (Algebra.adjoin k (s : Set K) : Set K) ∪ {v / i h ^ N})) ψ := by
  classical
  refine ⟨hSR, Cx.preservesCoeffs, _, _, 1, monicEquation (equationCoeff i (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N))
    (i (h ^ (N - 2) * h' ^ 2) * (v / i h ^ N) * i (Polynomial.eval θ (Polynomial.derivative g)))
    (i (Polynomial.eval θ (Polynomial.derivative g))) (taylorAtRoot q θ (Polynomial.eval θ (Polynomial.derivative g)) g))
    (taylorAtRoot q θ (Polynomial.eval θ (Polynomial.derivative g)) g).natDegree,
    Cx.weightedPowerSum_mem_mvPowerSeriesCoeffIn, monicEquation_monic _ _ Cx.one_le_equationDegree, monicEquation_coeff_mem _ _ _ Cx.equationCoeff_mem_polynomialSubalgebra, monicEquation_eval_weightedPowerSum _ _ _ Cx.one_le_equationDegree Cx.scaledDisplacement_mul_weightedPowerSum, ?_,
    Cx.equationCoeff_mem_polynomialSubalgebra 1, Subalgebra.one_mem _, ⟨0, by rw [coeff_one, if_pos rfl]; exact isUnitIn_one R'⟩,
    Cx.hasCoeffsIn_nonUnits_weightedPowerSum_sub hSR hu, ?_⟩
  · exact ⟨0, by rw [coeff_zero_eq_constantCoeff_apply, Cx.constantCoeff_derivative_monicEquation_eval]; exact isUnitIn_one R'⟩
  · intro f hf
    obtain ⟨P₁, h1, P₂, h2, hP, he⟩ := Cx.le_comap_unitDenominatorQuotients R' hf
    exact ⟨P₁, h1, P₂, h2, ⟨0, by rw [coeff_zero_eq_constantCoeff_apply]; exact hP⟩, he⟩

end SimpleRootRescaleData

end Desingularization.SemistableReduction.CubeTranslations.ScaledBallCarried
