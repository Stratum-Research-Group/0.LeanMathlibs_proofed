import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.LogChartVerticalPoints
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.JacobianParametersOverIntegers
noncomputable section
namespace Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.LogChart.PolynomialCoordinates
open MvPolynomial Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.ScaledVariables
universe u

variable {k : Type u} [Field k] {vk : Valuation k NNReal}

theorem polynomialCoordinatesAtVerticalPrimes_of_residueField (κ : Type u) [Field κ] (ρ : vk.integer →+* κ) (hρ : Function.Surjective ρ)
    (hker : ∀ a : vk.integer, ρ a = 0 ↔ vk (a : k) < 1) (hκ : JacobianParameters.ExistsJacobianParametersAtPrime κ) : VerticalCoordinates.PolynomialCoordinatesAtVerticalPrimes vk := by
  intro σ _ _ q hq hv
  obtain ⟨a, ha0', -, haq⟩ := hv
  have hpos : 0 < vk (a : k) := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 ha0')
  have hm : ∀ b : vk.integer, vk (b : k) < 1 → C b ∈ q := by
    intro b hb
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos hb
    have hc : vk ((b : k) ^ n / a) ≤ 1 := by
      rw [map_div₀, _root_.map_pow]; exact (div_le_one₀ hpos).2 hn.le
    have h1 : (C (b ^ n) : MvPolynomial σ vk.integer) =
        C a * C (⟨(b : k) ^ n / a, hc⟩ : vk.integer) := by
      rw [← C_mul]
      congr 1
      exact Subtype.ext (mul_div_cancel₀ _ ha0').symm
    exact hq.mem_of_pow_mem n (by rw [← C_pow, h1]; exact q.mul_mem_right _ haq)
  have hker' : RingHom.ker (map ρ : MvPolynomial σ vk.integer →+* MvPolynomial σ κ) ≤ q :=
    fun r hr =>
      (Ideal.span_le.2 (by intro x hx; exact hx.1)) (mem_span_C_of_map_eq_zero ρ q (fun x h0 => hm x ((hker x).1 h0)) r hr)
  have hsurj : Function.Surjective (map ρ : MvPolynomial σ vk.integer →+* MvPolynomial σ κ) :=
    map_surjective ρ hρ
  refine exists_jacobianParameters_of_isPrime_map ρ (fun x => ?_) hκ σ q (Ideal.map (map ρ) q) (Ideal.map_isPrime_of_surjective hsurj hker')
    (fun x => ⟨Ideal.mem_map_of_mem _, fun hx => ?_⟩)
  · obtain ⟨y, rfl⟩ := hρ x
    exact ⟨y, 1, by rw [_root_.map_one]; exact one_ne_zero, by rw [_root_.map_one, mul_one]⟩
  · have h1 : x ∈ Ideal.comap (map ρ) (Ideal.map (map ρ) q) := hx
    rw [Ideal.comap_map_of_surjective _ hsurj] at h1
    exact (sup_le le_rfl hker') h1

theorem polynomialCoordinatesAtVerticalPrimes_of_perfectResidueField (κ : Type u) [Field κ] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField κ] (ρ : vk.integer →+* κ)
    (hρ : Function.Surjective ρ)
    (hker : ∀ a : vk.integer, ρ a = 0 ↔ vk (a : k) < 1) : VerticalCoordinates.PolynomialCoordinatesAtVerticalPrimes vk :=
  polynomialCoordinatesAtVerticalPrimes_of_residueField κ ρ hρ hker (existsJacobianParametersAtPrime_of_dimensionFormula κ (dimensionFormulaFiniteType κ))

end Desingularization.SemistableReduction.FiniteNormalization.BlowupAlgebra.LogChart.PolynomialCoordinates
