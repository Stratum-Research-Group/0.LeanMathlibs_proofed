import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.GaussNormCoefficients
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RescaledCoefficients
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

noncomputable def rescaleFactor {ρ : ℕ} (μ ν : Fin ρ → K) (D : ℕ) (α : Fin ρ →₀ ℕ) : K :=
  ∏ i, μ i ^ α i * ν i ^ (D - α i)

noncomputable def rescaleCoeffs {ρ : ℕ} (q : MvPolynomial (Fin ρ) K) (μ ν : Fin ρ → K) (D : ℕ) :
    MvPolynomial (Fin ρ) K :=
  ∑ α ∈ q.support, MvPolynomial.monomial α (q.coeff α * (rescaleFactor μ ν D α)⁻¹)

theorem coeff_rescaleCoeffs {ρ : ℕ} (q : MvPolynomial (Fin ρ) K) (μ ν : Fin ρ → K) (D : ℕ) (β : Fin ρ →₀ ℕ) :
    (rescaleCoeffs q μ ν D).coeff β = q.coeff β * (rescaleFactor μ ν D β)⁻¹ := by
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

theorem rescaleFactor_ne_zero {ρ : ℕ} {μ ν : Fin ρ → K} (hμ : ∀ i, μ i ≠ 0) (hν : ∀ i, ν i ≠ 0) (D : ℕ) (α : Fin ρ →₀ ℕ) :
    rescaleFactor μ ν D α ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => mul_ne_zero (pow_ne_zero _ (hμ i)) (pow_ne_zero _ (hν i))

theorem homogenizedSum_rescaleCoeffs {ρ : ℕ} (q : MvPolynomial (Fin ρ) K) (D : ℕ) (F G : Fin ρ → MvPowerSeries σ K)
    {μ ν : Fin ρ → K} (hμ : ∀ i, μ i ≠ 0) (hν : ∀ i, ν i ≠ 0) :
    homogenizedSum (rescaleCoeffs q μ ν D) D (fun i => C (μ i) * F i) (fun i => C (ν i) * G i) = homogenizedSum q D F G := by
  unfold homogenizedSum
  have hterm : ∀ α, C ((rescaleCoeffs q μ ν D).coeff α) * ∏ i, (C (μ i) * F i) ^ α i * (C (ν i) * G i) ^ (D - α i)
      = (C (q.coeff α) * ∏ i, F i ^ α i * G i ^ (D - α i) : MvPowerSeries σ K) := by
    intro α
    have h1 : (∏ i, (C (μ i) * F i) ^ α i * (C (ν i) * G i) ^ (D - α i) : MvPowerSeries σ K)
        = C (rescaleFactor μ ν D α) * ∏ i, F i ^ α i * G i ^ (D - α i) := by
      unfold rescaleFactor
      rw [map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [mul_pow, mul_pow, map_mul, map_pow, map_pow]
      ring
    rw [h1, coeff_rescaleCoeffs, ← mul_assoc, ← map_mul, mul_assoc, inv_mul_cancel₀ (rescaleFactor_ne_zero hμ hν D α), mul_one]
  simp_rw [hterm]
  refine Finset.sum_subset (support_rescaleCoeffs_subset q μ ν D) fun α _ hα => ?_
  rw [MvPolynomial.notMem_support_iff, coeff_rescaleCoeffs] at hα
  have : q.coeff α = 0 := by
    rcases mul_eq_zero.1 hα with h | h
    · exact h
    · exact absurd h (inv_ne_zero (rescaleFactor_ne_zero hμ hν D α))
  rw [this, map_zero, zero_mul]

theorem hasUnitCoeff_of_gaussNorm_eq_one (hG : BallFamilies.GaussNormProperties k) {z : Subalgebra k K} (hN : IsNoetherianRing z) {w : SeminormPoint k K}
    (hwz : w.HasCenterOn z) {X : MvPowerSeries σ K} (hX : HasCoeffsIn (z : Set K) X) (h1 : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w X = 1) :
    HasUnitCoeff z X := by
  obtain ⟨d, hd⟩ := hG.attain hN (hG.isNonarchimedeanMulSeminorm_of_hasCenter hwz) hX
  refine ⟨d, ?_⟩
  have hv : w.v (coeff d X) = 1 := by rw [← hd]; exact h1
  by_contra hn
  have := (hwz.2 _ (hX d)).2.2 hn
  linarith

theorem gaussNorm_eq_one_of_constantCoeff_eq_one (hG : BallFamilies.GaussNormProperties k) {z : Subalgebra k K} {w : SeminormPoint k K} (hwz : w.HasCenterOn z)
    {s : MvPowerSeries σ K} (hs : HasCoeffsIn (z : Set K) s) (h0 : constantCoeff s = 1) : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w s = 1 := by
  have h := hG.le_gaussNorm (hG.isNonarchimedeanMulSeminorm_of_hasCenter hwz) hs
  have h2 := h.1 0
  rw [coeff_zero_eq_constantCoeff_apply, h0, w.one] at h2
  exact le_antisymm h.2.1 h2

theorem gaussNorm_mul_of_C_mul_hasCoeffsIn (hG : BallFamilies.GaussNormProperties k) [Finite σ] {z : Subalgebra k K} (hN : IsNoetherianRing z)
    {w : SeminormPoint k K} (hwz : w.HasCenterOn z) {M : K} (hM : IsUnitIn w.R M) {X Y : MvPowerSeries σ K}
    (hMX : HasCoeffsIn (z : Set K) (C M * X)) (hY : HasCoeffsIn (z : Set K) Y) (hX : HasCoeffsIn (w.R : Set K) X) :
    Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w (Y * X) = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w Y * Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w X := by
  have hm := (hG.gs_mul hN (hG.isNonarchimedeanMulSeminorm_of_hasCenter hwz) hY hMX).1
  have hzw : z ≤ w.R := hwz.1
  have hYw : HasCoeffsIn (w.R : Set K) Y := hasCoeffsIn_mono hzw hY
  have e1 : Y * (C M * X) = C M * (Y * X) := by ring
  rw [e1] at hm
  change Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w (C M * (Y * X)) = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w Y * Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w (C M * X) at hm
  rw [gaussNorm_C_mul hM.1 (hasCoeffsIn_mul hYw hX), gaussNorm_C_mul hM.1 hX] at hm
  have hv := toFun_ne_zero_of_isUnitIn hM
  have : w.v M * Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w (Y * X) = w.v M * (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w Y * Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w X) := by rw [hm]; ring
  exact mul_left_cancel₀ hv this

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RescaledCoefficients
