import Desingularization.SemistableReduction.SeriesFamilies.BallPresentations
import Desingularization.SemistableReduction.SeriesFamilies.CompExpand
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.LogCoordinateSystems
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_mul_pow_mem_of_isIntegral {A : Subalgebra k K} (hA : SpansFractionField A) {x : K} (hx : IsIntegral A x) :
    ∃ d ∈ A, d ≠ 0 ∧ ∀ n : ℕ, d * x ^ n ∈ A := by
  classical
  obtain ⟨p, hpm, hp⟩ := hx
  set m := p.natDegree
  have hf := fun i : ℕ => hA (x ^ i)
  choose a ha b hb hb0 hxab using hf
  refine ⟨∏ i ∈ Finset.range (m + 1), b i, Subalgebra.prod_mem _ (fun i _ => hb i),
    Finset.prod_ne_zero_iff.2 (fun i _ => hb0 i), ?_⟩
  have hlow : ∀ i ∈ Finset.range (m + 1), (∏ j ∈ Finset.range (m + 1), b j) * x ^ i ∈ A := by
    intro i hi
    rw [← Finset.mul_prod_erase _ _ hi, mul_comm (b i), mul_assoc, hxab i, mul_div_cancel₀ _ (hb0 i)]
    exact Subalgebra.mul_mem _ (Subalgebra.prod_mem _ (fun j _ => hb j)) (ha i)
  intro n
  set q := (Polynomial.X ^ n : Polynomial A) %ₘ p
  have hq : Polynomial.aeval x q = x ^ n := by
    have h := Polynomial.modByMonic_add_div (Polynomial.X ^ n : Polynomial A) p
    have h2 := congrArg (Polynomial.aeval x) h
    have hp' : Polynomial.aeval x p = 0 := by rw [Polynomial.aeval_def]; exact hp
    rw [map_add, map_mul, hp', zero_mul, add_zero] at h2
    simpa using h2
  have hdeg : q.natDegree < m + 1 :=
    Nat.lt_succ_of_le (Polynomial.natDegree_modByMonic_le _ hpm)
  rw [← hq, Polynomial.aeval_eq_sum_range' hdeg, Finset.mul_sum]
  refine Subalgebra.sum_mem _ (fun i hi => ?_)
  rw [Algebra.smul_def, mul_left_comm]
  exact Subalgebra.mul_mem _ (by simp) (hlow i hi)

theorem hasCoeffsIn_of_mem_spec_normalize (hK : CoeffPreservationProperties k) (hB : SubalgebraSpectrumProperties k) {σ : Type} [Finite σ] (τ : SeriesAlgHom k K σ)
    (A R z : Subalgebra k K) (hτ : IsDeformation τ) (hz : IsPoint z) (hA : SpansFractionField A)
    (hAz : ∀ f ∈ A, HasCoeffsIn (z : Set K) (τ f)) (hR : R ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization A)) (hRz : R ≤ z) :
    ∀ f ∈ R, HasCoeffsIn (z : Set K) (τ f) := by
  obtain ⟨-, hzn, -, hzN, -⟩ := hB.pt hz
  have hint : ∀ x ∈ {x : K | IsIntegral A x}, HasCoeffsIn (z : Set K) (τ x) := by
    intro x hx
    obtain ⟨d, hd, hd0, hdn⟩ := exists_mul_pow_mem_of_isIntegral hA hx
    have hD : τ d ≠ 0 := by
      intro h
      apply hd0
      rw [← hτ d, h, map_zero]
    refine hK.cic hzN hzn hD (fun n => ?_)
    rw [← map_pow, ← map_mul]
    exact hAz _ (hdn n)
  have hnorm : ∀ x ∈ Desingularization.LogRegularModels.normalization A, HasCoeffsIn (z : Set K) (τ x) := hK.kadjoin τ hint
  obtain ⟨-, -, hloc⟩ := hB.spec_iff.1 hR
  intro f hf
  obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hloc f hf
  have hbz : Desingularization.LogRegularModels.IsUnitIn z b := ⟨hRz hbU.1, hbU.2.1, hRz hbU.2.2⟩
  have hτb := hnorm b hb
  have hc : constantCoeff (τ b) = b := hτ b
  obtain ⟨hinv, hmul⟩ := FlattenSeries.hasCoeffsIn_inv_of_isUnit (R := z) hτb (by rw [hc]; exact hbz)
  have hbinv : τ b⁻¹ = (τ b)⁻¹ := by
    have h1 : τ b * τ b⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hbU.2.1, map_one]
    calc τ b⁻¹ = (τ b)⁻¹ * (τ b * τ b⁻¹) := by rw [← mul_assoc, mul_comm (τ b)⁻¹, hmul, one_mul]
      _ = (τ b)⁻¹ := by rw [h1, mul_one]
  rw [div_eq_mul_inv, map_mul, hbinv, FlattenSeries.hasCoeffsIn_iff_mem_seriesSubring]
  exact Subring.mul_mem _ ((FlattenSeries.hasCoeffsIn_iff_mem_seriesSubring z _).1 (hnorm a ha)) ((FlattenSeries.hasCoeffsIn_iff_mem_seriesSubring z _).1 hinv)

end Desingularization.SemistableReduction.BallFamilies.LogCoordinateSystems
