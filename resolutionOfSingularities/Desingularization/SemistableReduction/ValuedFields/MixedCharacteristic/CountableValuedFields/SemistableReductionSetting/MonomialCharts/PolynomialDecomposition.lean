import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.LocalUniformizationReduction.MonomialDecomposition
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.LocalUniformizationReduction.PolynomialDecomposition
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CountableValuedFields.SemistableReductionSetting.MonomialCharts.MonomialChart
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CountableValuedFields.SemistableReductionSetting.MonomialCharts.Monomialization
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CountableValuedFields.SemistableReductionSetting.SemistableReductionSetting
open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.HenselianCase.LocalReduction.ChartRefinement
open Desingularization.SemistableReduction.RegularModels Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.LocalUniformizationReduction
open Desingularization.SemistableReduction.RegularModels
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.HenselianCase
open Desingularization.SemistableReduction.RegularModels.LocalUniformization
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm hiding linkOfVertex

theorem exists_polynomial_decomposition {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) (p r s : ℕ)
    (x : Fin r → Ω) (W : Fin s → Ω) (θ : Ω) : PolynomialDecomposition w C x W θ p := by
  classical
  intro _ _ hsh _ f hf hf0
  have hx : ∀ i, x i ≠ 0 := hsh.1.1
  have hxw : ∀ i, w (x i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).2 (hx i)
  obtain ⟨Q, rfl⟩ := mem_range_evaluation hf
  have hQ : exceptionalMap C x W Q = ∑ a ∈ Q.support,
      (MvPolynomial.aeval W : MvPolynomial (Fin s) C →ₐ[C] Ω) (Q.coeff a) * ∏ i, x i ^ a i :=
    MvPolynomial.eval₂_eq' _ _ _
  choose! γ hγ P hP hP1 hP2 using fun a (ha : a ∈ Q.support) => isPrimitive (w := w) (MvPolynomial.mem_support_iff.1 ha)
  obtain ⟨u, hu⟩ : ∃ u : (Fin r →₀ ℕ) → Ω, ∀ a,
      u a = (MvPolynomial.aeval W : MvPolynomial (Fin s) C →ₐ[C] Ω) (P a) := ⟨_, fun _ => rfl⟩
  have hu1 : ∀ a ∈ Q.support, w (u a) = 1 := fun a ha => by rw [hu]; exact hsh.2.1 (P a) (hP1 a ha) (hP2 a ha)
  have hu0 : ∀ a ∈ Q.support, u a ≠ 0 := fun a ha => ne_zero_of_valuation_eq_one (hu1 a ha)
  have huR : ∀ a ∈ Q.support, ∀ (π : C) (x' : Fin r → Ω), u a ∈ LocalizedCoordinateRing w C π x' W θ := fun a ha π x' => by
    rw [hu]; exact mem_center_of_mem (eval_mem_chartRing (hP1 a ha))
  obtain ⟨T, hT⟩ : ∃ T : (Fin r →₀ ℕ) → Ω, ∀ a, T a = ((γ a : C) : Ω) * (∏ i, x i ^ a i) * u a := ⟨_, fun _ => rfl⟩
  have hγΩ : ∀ a ∈ Q.support, ((γ a : C) : Ω) ≠ 0 := fun a ha => by exact_mod_cast hγ a ha
  have hX0 : ∀ a : Fin r →₀ ℕ, ∏ i, x i ^ a i ≠ 0 := fun a =>
    Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hx i)
  have hT0 : ∀ a ∈ Q.support, T a ≠ 0 := fun a ha => by
    rw [hT]; exact mul_ne_zero (mul_ne_zero (hγΩ a ha) (hX0 a)) (hu0 a ha)
  have hwT : ∀ a ∈ Q.support, w (T a) = w ((γ a : C) : Ω) * ∏ i, w (x i) ^ a i := fun a ha => by
    rw [hT, map_mul, map_mul, hu1 a ha, mul_one, map_prod]
    simp only [map_pow]
  have hTa : ∀ a ∈ Q.support,
      (MvPolynomial.aeval W : MvPolynomial (Fin s) C →ₐ[C] Ω) (Q.coeff a) * ∏ i, x i ^ a i = T a :=
    fun a ha => by
    rw [hP a ha, map_mul, hT, hu]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C]
    change ((γ a : C) : Ω) * _ * _ = _
    ring
  have hdist : ∀ a ∈ Q.support, ∀ b ∈ Q.support, w (T a) = w (T b) → a = b := by
    intro a ha b hb h
    rw [hwT a ha, hwT b hb] at h
    have hga : w ((γ a : C) : Ω) ≠ 0 := (Valuation.ne_zero_iff w).2 (hγΩ a ha)
    have hXb : ∏ i, w (x i) ^ b i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hxw i)
    have key := hsh.1.2 (fun i => (a i : ℤ) - b i) (γ b / γ a) (div_ne_zero (hγ b hb) (hγ a ha)) (by
      rw [show ∏ i, w (x i) ^ ((a i : ℤ) - b i) = (∏ i, w (x i) ^ a i) / ∏ i, w (x i) ^ b i by
        rw [← Finset.prod_div_distrib]
        exact Finset.prod_congr rfl fun i _ => by rw [zpow_sub₀ (hxw i), zpow_natCast, zpow_natCast]]
      push_cast
      rw [map_div₀, div_eq_div_iff hXb hga, mul_comm]
      exact h)
    ext i
    have := congr_fun key i
    simp only [Pi.zero_apply] at this
    omega
  have hQ0 : Q ≠ 0 := fun h0 => hf0 (by rw [h0, map_zero])
  obtain ⟨a₀, ha₀, hmax⟩ := Finset.exists_max_image Q.support (fun a => w (T a))
    (by rw [Finset.nonempty_iff_ne_empty, Ne, MvPolynomial.support_eq_empty]; exact hQ0)
  have hlt : ∀ a ∈ Q.support.erase a₀, w (T a) < w (T a₀) := fun a ha => by
    obtain ⟨hne, ha'⟩ := Finset.mem_erase.1 ha
    exact lt_of_le_of_ne (hmax a ha') fun h => hne (hdist a ha' a₀ ha₀ h)
  have hpos : 0 < w (T a₀) := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 (hT0 a₀ ha₀))
  have hρlt : ∀ a ∈ Q.support.erase a₀, w (T a / T a₀) < 1 := fun a ha => by
    rw [map_div₀, div_lt_one₀ hpos]; exact hlt a ha
  have hρmono : ∀ a ∈ Q.support.erase a₀, AllMonomials w C x W θ (T a / T a₀) := by
    intro a ha
    have ha' := (Finset.mem_erase.1 ha).2
    have hX : ∏ i, x i ^ ((a i : ℤ) - a₀ i) = (∏ i, x i ^ a i) / ∏ i, x i ^ a₀ i := by
      rw [← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl fun i _ => by rw [zpow_sub₀ (hx i), zpow_natCast, zpow_natCast]
    have e : T a / T a₀ = (u a * (u a₀)⁻¹) *
        (algebraMap C Ω (γ a * (γ a₀)⁻¹) * ∏ i, x i ^ ((a i : ℤ) - a₀ i)) := by
      have h1 := hu0 a₀ ha₀
      have h2 := hγΩ a₀ ha₀
      have h3 := hX0 a₀
      rw [hX, map_mul, map_inv₀, hT, hT]
      change _ = u a * (u a₀)⁻¹ * (((γ a : C) : Ω) * ((γ a₀ : C) : Ω)⁻¹ * _)
      field_simp
    refine ⟨γ a * (γ a₀)⁻¹, mul_ne_zero (hγ a ha') (inv_ne_zero (hγ a₀ ha₀)), fun i => (a i : ℤ) - a₀ i,
      u a * (u a₀)⁻¹, by rw [e]; ring, fun π x' _ => ⟨center_mul (huR a ha' π x') (center_inv (huR a₀ ha₀ π x') (hu1 a₀ ha₀)),
      by rw [map_mul, map_inv₀, hu1 a ha', hu1 a₀ ha₀, inv_one, one_mul]⟩⟩
  have hsum : ∑ a ∈ Q.support, T a = T a₀ * (1 + ∑ a ∈ Q.support.erase a₀, T a / T a₀) := by
    rw [← Finset.add_sum_erase _ _ ha₀, mul_add, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    have := hT0 a₀ ha₀
    field_simp
  refine ⟨γ a₀, hγ a₀ ha₀, fun i => (a₀ i : ℤ), u a₀ * (1 + ∑ a ∈ Q.support.erase a₀, T a / T a₀), ?_, ?_⟩
  · rw [hQ, Finset.sum_congr rfl hTa, hsum, hT]
    simp only [zpow_natCast]
    change _ = ((γ a₀ : C) : Ω) * _ * _
    ring
  · refine EventuallyUnit.mul ⟨∅, by simp, fun π x' _ _ => ⟨huR a₀ ha₀ π x', hu1 a₀ ha₀⟩⟩ ?_
    refine ⟨(Q.support.erase a₀).image fun a => T a / T a₀, fun m hm => ?_, fun π x' hadm hs => ?_⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hm
      exact hρmono a ha
    · have hR : ∀ a ∈ Q.support.erase a₀, T a / T a₀ ∈ LocalizedCoordinateRing w C π x' W θ := fun a ha =>
        (hs _ (Finset.mem_image.2 ⟨a, ha, rfl⟩)).2.1 (hρlt a ha).le
      refine ⟨(valuationCenterSubset (BlowupChartRing w C π x' W θ)).add_mem (valuationCenterSubset (BlowupChartRing w C π x' W θ)).one_mem
        ((valuationCenterSubset (BlowupChartRing w C π x' W θ)).sum_mem fun a ha => hR a ha), ?_⟩
      have hs1 : w (∑ a ∈ Q.support.erase a₀, T a / T a₀) < w 1 := by
        rw [map_one]; exact Valuation.map_sum_lt w one_ne_zero hρlt
      rw [Valuation.map_add_eq_of_lt_left w hs1, map_one]

theorem monomial_chart (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : Monomialization p w C :=
  monomial_chart_of_valuation fun r s x W θ => exists_polynomial_decomposition w C p r s x W θ

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.HenselianCase.LocalReduction.ChartRefinement
