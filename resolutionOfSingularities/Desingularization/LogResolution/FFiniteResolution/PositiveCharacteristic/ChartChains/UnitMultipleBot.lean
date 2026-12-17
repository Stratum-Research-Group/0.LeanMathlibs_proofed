import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.LocalizationPreservesMonomials
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.UnitMultiples
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.CubeCoordinateDataExists

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

theorem isUnitMultiple_bot_one (τ : PowerSeriesHom k K σ) : IsUnitMultiple ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) τ 1 :=
  isUnitMultiple_bot_of_eq_C (by rw [map_one, map_one])

theorem isUnitMultiple_bot_mul {τ : PowerSeriesHom k K σ} {f g : K} (hf : IsUnitMultiple ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) τ f)
    (hg : IsUnitMultiple ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) τ g) :
    IsUnitMultiple ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) τ (f * g) := by
  obtain ⟨u, hu, hu1, hfu⟩ := hf
  obtain ⟨w, hw, hw1, hgw⟩ := hg
  refine ⟨u * w, Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.RegularChartLogCoord.hasCoeffsIn_mul hu hw, by rw [map_mul, hu1, hw1, mul_one], ?_⟩
  rw [map_mul, hfu, hgw, map_mul]
  ring

theorem isUnitMultiple_bot_inv {τ : PowerSeriesHom k K σ} {f : K} (hf0 : f ≠ 0)
    (hf : IsUnitMultiple ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) τ f) :
    IsUnitMultiple ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) τ f⁻¹ := by
  obtain ⟨u, hu, hu1, hfu⟩ := hf
  have h1 : τ f⁻¹ * τ f = 1 := by rw [← map_mul, inv_mul_cancel₀ hf0, map_one]
  have hwu : (C f * τ f⁻¹) * u = 1 := by
    rw [← h1, hfu]
    ring
  refine ⟨C f * τ f⁻¹, Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.RegularChartLogCoord.hasCoeffsIn_inv_of_constantCoeff_eq_one hu hu1 hwu, ?_, ?_⟩
  · have h2 := congrArg constantCoeff hwu
    rw [map_mul, hu1, mul_one, map_one] at h2
    exact h2
  · rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hf0, map_one, one_mul]

theorem isUnitMultiple_bot_zpow {τ : PowerSeriesHom k K σ} {f : K} (hf0 : f ≠ 0)
    (hf : IsUnitMultiple ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) τ f)
    (n : ℤ) : IsUnitMultiple ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) τ (f ^ n) := by
  have hpow : ∀ m : ℕ, IsUnitMultiple ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) τ (f ^ m) := by
    intro m
    induction m with
    | zero => rw [pow_zero]; exact isUnitMultiple_bot_one τ
    | succ m ih => rw [pow_succ]; exact isUnitMultiple_bot_mul ih hf
  cases n with
  | ofNat m => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hpow m
  | negSucc m => rw [zpow_negSucc]; exact isUnitMultiple_bot_inv (pow_ne_zero _ hf0) (hpow _)

theorem isUnitMultiple_bot_prod {τ : PowerSeriesHom k K σ} {ι : Type*} (s : Finset ι) (g : ι → K)
    (hg : ∀ i ∈ s, IsUnitMultiple ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) τ (g i)) :
    IsUnitMultiple ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) τ (∏ i ∈ s, g i) :=
  Finset.prod_induction g (IsUnitMultiple ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) τ)
    (fun _ _ => isUnitMultiple_bot_mul) (isUnitMultiple_bot_one τ) hg

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.CubeCoordinateDataExists
