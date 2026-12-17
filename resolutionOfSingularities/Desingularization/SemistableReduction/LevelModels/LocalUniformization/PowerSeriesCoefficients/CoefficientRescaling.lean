import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.ValueOneElements
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HomogenizationCoeffs
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ : Type}

noncomputable def pairScale {ρ : ℕ} (μ ν : Fin ρ → K) (D : ℕ) (α : Fin ρ →₀ ℕ) : K :=
  ∏ i, μ i ^ α i * ν i ^ (D - α i)

noncomputable def rescaleCoeffs {ρ : ℕ} (q : MvPolynomial (Fin ρ) K) (μ ν : Fin ρ → K) (D : ℕ) :
    MvPolynomial (Fin ρ) K :=
  ∑ α ∈ q.support, MvPolynomial.monomial α (q.coeff α * (pairScale μ ν D α)⁻¹)

theorem coeff_rescaleCoeffs {ρ : ℕ} (q : MvPolynomial (Fin ρ) K) (μ ν : Fin ρ → K) (D : ℕ) (β : Fin ρ →₀ ℕ) :
    (rescaleCoeffs q μ ν D).coeff β = q.coeff β * (pairScale μ ν D β)⁻¹ := by
  classical
  unfold rescaleCoeffs
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.1 h, zero_mul]

theorem support_rescaleCoeffs_subset {ρ : ℕ} (q : MvPolynomial (Fin ρ) K) (μ ν : Fin ρ → K) (D : ℕ) :
    (rescaleCoeffs q μ ν D).support ⊆ q.support := by
  intro β hβ
  rw [MvPolynomial.mem_support_iff, coeff_rescaleCoeffs] at hβ
  rw [MvPolynomial.mem_support_iff]
  intro h
  exact hβ (by rw [h, zero_mul])

theorem pairScale_ne_zero {ρ : ℕ} {μ ν : Fin ρ → K} (hμ : ∀ i, μ i ≠ 0) (hν : ∀ i, ν i ≠ 0) (D : ℕ) (α : Fin ρ →₀ ℕ) :
    pairScale μ ν D α ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => mul_ne_zero (pow_ne_zero _ (hμ i)) (pow_ne_zero _ (hν i))

theorem homogenization_rescaleCoeffs {ρ : ℕ} (q : MvPolynomial (Fin ρ) K) (D : ℕ) (F G : Fin ρ → MvPowerSeries σ K)
    {μ ν : Fin ρ → K} (hμ : ∀ i, μ i ≠ 0) (hν : ∀ i, ν i ≠ 0) :
    homogenization (rescaleCoeffs q μ ν D) D (fun i => C (μ i) * F i) (fun i => C (ν i) * G i) = homogenization q D F G := by
  unfold homogenization
  have hterm : ∀ α, C ((rescaleCoeffs q μ ν D).coeff α) * ∏ i, (C (μ i) * F i) ^ α i * (C (ν i) * G i) ^ (D - α i)
      = (C (q.coeff α) * ∏ i, F i ^ α i * G i ^ (D - α i) : MvPowerSeries σ K) := by
    intro α
    have h1 : (∏ i, (C (μ i) * F i) ^ α i * (C (ν i) * G i) ^ (D - α i) : MvPowerSeries σ K)
        = C (pairScale μ ν D α) * ∏ i, F i ^ α i * G i ^ (D - α i) := by
      unfold pairScale
      rw [map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [mul_pow, mul_pow, map_mul, map_pow, map_pow]
      ring
    rw [h1, coeff_rescaleCoeffs, ← mul_assoc, ← map_mul, mul_assoc, inv_mul_cancel₀ (pairScale_ne_zero hμ hν D α), mul_one]
  simp_rw [hterm]
  refine Finset.sum_subset (support_rescaleCoeffs_subset q μ ν D) fun α _ hα => ?_
  rw [MvPolynomial.notMem_support_iff, coeff_rescaleCoeffs] at hα
  have : q.coeff α = 0 := by
    rcases mul_eq_zero.1 hα with h | h
    · exact h
    · exact absurd h (inv_ne_zero (pairScale_ne_zero hμ hν D α))
  rw [this, map_zero, zero_mul]

theorem gaussNorm_eq_one_of_constantCoeff_eq_one (hG : BallFamilies.GaussNormProperties vk) {z : Subalgebra vk.integer K} {w : SeminormPoint vk K} (hwz : w.HasCenter z)
    {s : MvPowerSeries σ K} (hs : HasCoeffsIn (z : Set K) s) (h0 : constantCoeff s = 1) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w s = 1 := by
  have h := hG.le_gaussNorm (hG.isBoundedMulSeminorm_toFun_of_hasCenter hwz) hs
  have h2 := h.1 0
  rw [coeff_zero_eq_constantCoeff_apply, h0, w.one] at h2
  exact le_antisymm h.2.1 h2

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HomogenizationCoeffs
