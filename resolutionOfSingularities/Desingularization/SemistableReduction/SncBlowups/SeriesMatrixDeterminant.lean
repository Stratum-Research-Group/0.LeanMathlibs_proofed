import Desingularization.SemistableReduction.SncBlowups.SeriesMatrix
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.SingularLocusIdeals.MulInvIdealMinorsHasCoeffs
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem constantCoeff_det_seriesMatrix {ξ : Subalgebra k K} {σ : Type} {c : ℕ} (ρ : ξ →ₐ[k] K')
    (U : (σ →₀ ℕ) → Fin c → Fin c → ξ) (hU0 : ∀ i l, U 0 i l = if i = l then 1 else 0) :
    constantCoeff (seriesMatrix ρ U).det = 1 := by
  rw [RingHom.map_det, show (constantCoeff : MvPowerSeries σ K' →+* K').mapMatrix (seriesMatrix ρ U) = 1 from ?_,
    Matrix.det_one]
  ext j l
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_seriesMatrix, hU0,
    Matrix.one_apply]
  split_ifs <;> simp

theorem coeff_mul_det_seriesMatrix_mem_closure {ξ : Subalgebra k K} (ρ : ξ →ₐ[k] K') {σ : Type} (τ : K →ₐ[k] MvPowerSeries σ K)
    (τ' : K' →ₐ[k] MvPowerSeries σ K') {c : ℕ} {y : Fin c → K} {I : Set K}
    (hξ : ∀ (f : ξ) d, coeff d (τ f) ∈ ξ) (hρ : ∀ (f : ξ) d, coeff d (τ' (ρ f)) = ρ ⟨_, hξ f d⟩)
    (U : (σ →₀ ℕ) → Fin c → Fin c → ξ) (hU : ∀ e i, coeff e (τ (y i)) = ∑ l, (U e i l : K) * y l)
    (hII : ∀ f ∈ I, HasCoeffsIn I (τ f)) {δ : K'} (hδ : δ ∈ conormalMinors ρ y I) (d : σ →₀ ℕ) :
    coeff d (τ' δ * (seriesMatrix ρ U).det) ∈ AddSubmonoid.closure (conormalMinors ρ y I) := by
  classical
  obtain ⟨f, a, hf, rfl⟩ := hδ
  choose g hgf hga using fun i => (hf i).2
  have hM : (Matrix.of a).map τ' * seriesMatrix ρ U = Matrix.of fun i l => ∑ j, τ' (ρ (g i j)) * seriesMatrix ρ U j l := by
    ext i l
    simp [Matrix.mul_apply, hga]
  rw [AlgHom.map_det, ← Matrix.det_mul, AlgHom.mapMatrix_apply, hM, coeff_det]
  refine AddSubmonoid.sum_mem _ fun l _ => AddSubmonoid.subset_closure ?_
  refine ⟨fun i => coeff (l i) (τ (f i)), _, fun i => ⟨hII _ (hf i).1 _, coeffMatrixProduct τ hξ U (g i) (l i), ?_, ?_⟩, rfl⟩
  · show coeff (l i) (τ (f i)) = _
    rw [hgf i, coeff_sum_mul_eq_coeffMatrixProduct τ hξ U hU]
  · intro j
    simp only [Matrix.of_apply]
    rw [map_coeffMatrixProduct τ τ' ρ hξ hρ]

end
end Desingularization.SemistableReduction.SingularLocusIdeals.MulInvIdealMinorsHasCoeffs
