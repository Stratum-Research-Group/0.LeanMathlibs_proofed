import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.UniformizationStates.ResidueLift
import Desingularization.LogResolution.UniformizationStates.PolynomialActions
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.TaylorExpansion
import Desingularization.LogResolution.FFiniteResolution.PBasis.PDegreeTranscendenceDegree
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisOfFields
open scoped NNReal
open Filter Topology

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.GaussNorm

theorem exists_one_lt_pow_three_mul_lt_one {ϑ : ℝ≥0} (h0 : 0 < ϑ) (h1 : ϑ < 1) : ∃ c : ℝ≥0, 1 < c ∧ c ^ 3 * ϑ < 1 := by
  have hi : 1 < ϑ⁻¹ := by rw [one_lt_inv₀ h0]; exact h1
  set y : ℝ≥0 := (1 + ϑ⁻¹) / 2
  have hy1 : 1 < y := by
    rw [← NNReal.coe_lt_coe]; simp only [y, NNReal.coe_div, NNReal.coe_add, NNReal.coe_one,
      NNReal.coe_ofNat]
    have := NNReal.coe_lt_coe.2 hi; simp only [NNReal.coe_one] at this; linarith
  have hy2 : y < ϑ⁻¹ := by
    rw [← NNReal.coe_lt_coe]; simp only [y, NNReal.coe_div, NNReal.coe_add, NNReal.coe_one,
      NNReal.coe_ofNat]
    have := NNReal.coe_lt_coe.2 hi; simp only [NNReal.coe_one] at this; linarith
  refine ⟨y ^ (((3 : ℕ) : ℝ)⁻¹), NNReal.one_lt_rpow hy1 (by positivity), ?_⟩
  rw [NNReal.rpow_inv_natCast_pow y (by norm_num)]
  calc y * ϑ < ϑ⁻¹ * ϑ := mul_lt_mul_of_pos_right hy2 h0
    _ = 1 := inv_mul_cancel₀ h0.ne'

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {θ : K →ₐ[k] PowerSeries K} {ρ c0 : ℝ≥0} {A : Subalgebra k K} {W : K}
  {F : Type*} [NormedField F] [CompleteSpace F] [IsUltrametricDist F]

structure IsResidueLift (h : WeierstrassDivisionData v θ ρ A W) (σ0 : K →+* F) (ρ' : ℝ≥0) (jH : A ⧸ residueZeroIdeal h →+* F) : Prop where
  iso : ∀ y, ‖jH y‖₊ = residueValuation h y
  close : ∀ s : A, IsIndexZero v θ ρ s → ‖jH (Ideal.Quotient.mk (residueZeroIdeal h) s) - σ0 s‖₊ < v s
  seq : ∀ y, ∀ δ : ℝ≥0, 0 < δ → ∃ a : A, Ideal.Quotient.mk (residueZeroIdeal h) a = y ∧
    ‖jH y - σ0 a‖₊ ≤ δ ∧ Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ' a ≤ residueValuation h y
  rle : ρ' ≤ ρ
  rpos : 0 < ρ'
  Wlt : v W < Desingularization.LogResolution.AlgClosedValuedFields.gaussNorm v θ ρ' W

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {θ : K →ₐ[k] PowerSeries K} {ρ c0 : ℝ≥0} {A : Subalgebra k K} {W : K}
  {F : Type*} [NormedField F] [CompleteSpace F] [IsUltrametricDist F]

theorem evalMonomial_single {H : Type*} [Field H] {p : ℕ} [Fact p.Prime] {n : ℕ} (u : Fin n → H) (i : Fin n) :
    evalMonomial u (Pi.single i ⟨1, (Fact.out : p.Prime).one_lt⟩ : Fin n → Fin p) = u i := by
  rw [evalMonomial, Finset.prod_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj]; simp)
    (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same, pow_one]

theorem ringMonomial_single {B : Type*} [CommRing B] {p : ℕ} [Fact p.Prime] {n : ℕ} (ut : Fin n → B) (i : Fin n) :
    ringMonomial p ut (Pi.single i ⟨1, (Fact.out : p.Prime).one_lt⟩ : Fin n → Fin p) = ut i := by
  rw [ringMonomial, Finset.prod_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj]; simp)
    (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same, pow_one]

end
end Desingularization.LogResolution.AlgClosedValuedFields.GaussNorm
