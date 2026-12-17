import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.LocalUniformizationReduction.LocalUniformization
open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.LocalUniformizationReduction
open Desingularization.SemistableReduction.RegularModels Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {B : Subalgebra (valuationRing k w) Ω}

theorem ne_zero_of_valuation_eq_one {f : Ω} (h : w f = 1) : f ≠ 0 := fun h0 => by
  rw [h0, map_zero] at h; exact zero_ne_one h

theorem mem_center_of_mem {g : Ω} (hg : g ∈ B) : g ∈ valuationCenter w B :=
  ⟨g, hg, 1, B.one_mem, map_one w, (div_one g).symm⟩

theorem one_mem_center : (1 : Ω) ∈ valuationCenter w B := mem_center_of_mem B.one_mem

theorem center_mul {f₁ f₂ : Ω} (h₁ : f₁ ∈ valuationCenter w B) (h₂ : f₂ ∈ valuationCenter w B) : f₁ * f₂ ∈ valuationCenter w B := by
  obtain ⟨g₁, hg₁, d₁, hd₁, e₁, rfl⟩ := h₁
  obtain ⟨g₂, hg₂, d₂, hd₂, e₂, rfl⟩ := h₂
  exact ⟨g₁ * g₂, B.mul_mem hg₁ hg₂, d₁ * d₂, B.mul_mem hd₁ hd₂, by rw [map_mul, e₁, e₂, one_mul],
    div_mul_div_comm _ _ _ _⟩

theorem center_add {f₁ f₂ : Ω} (h₁ : f₁ ∈ valuationCenter w B) (h₂ : f₂ ∈ valuationCenter w B) : f₁ + f₂ ∈ valuationCenter w B := by
  obtain ⟨g₁, hg₁, d₁, hd₁, e₁, rfl⟩ := h₁
  obtain ⟨g₂, hg₂, d₂, hd₂, e₂, rfl⟩ := h₂
  exact ⟨g₁ * d₂ + d₁ * g₂, B.add_mem (B.mul_mem hg₁ hd₂) (B.mul_mem hd₁ hg₂), d₁ * d₂, B.mul_mem hd₁ hd₂,
    by rw [map_mul, e₁, e₂, one_mul], div_add_div _ _ (ne_zero_of_valuation_eq_one e₁) (ne_zero_of_valuation_eq_one e₂)⟩

theorem center_inv {f : Ω} (h : f ∈ valuationCenter w B) (h1 : w f = 1) : f⁻¹ ∈ valuationCenter w B := by
  obtain ⟨g, hg, d, hd, e, rfl⟩ := h
  have hg1 : w g = 1 := by rw [map_div₀, e, div_one] at h1; exact h1
  exact ⟨d, hd, g, hg, hg1, inv_div g d⟩

end

section
variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {C : Subfield Ω} {B : Subalgebra (valuationRing C w) Ω}
  {r : ℕ} {x : Fin r → Ω}

theorem prod_zpow_add (hx : ∀ i, x i ≠ 0) (a b : Fin r → ℤ) :
    ∏ i, x i ^ (a + b) i = (∏ i, x i ^ a i) * ∏ i, x i ^ b i := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => zpow_add₀ (hx i) _ _

theorem prod_zpow_neg (a : Fin r → ℤ) : ∏ i, x i ^ (-a) i = (∏ i, x i ^ a i)⁻¹ := by
  rw [← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [Pi.neg_apply, zpow_neg]

theorem Monomialization.mul (hx : ∀ i, x i ≠ 0) {ψ₁ ψ₂ : Ω} (h₁ : Monomialization w C (valuationCenter w B) x ψ₁)
    (h₂ : Monomialization w C (valuationCenter w B) x ψ₂) : Monomialization w C (valuationCenter w B) x (ψ₁ * ψ₂) := by
  obtain ⟨γ₁, hγ₁, e₁, he₁, we₁, a₁, rfl⟩ := h₁
  obtain ⟨γ₂, hγ₂, e₂, he₂, we₂, a₂, rfl⟩ := h₂
  refine ⟨γ₁ * γ₂, mul_ne_zero hγ₁ hγ₂, e₁ * e₂, center_mul he₁ he₂, by rw [map_mul, we₁, we₂, one_mul],
    a₁ + a₂, ?_⟩
  rw [prod_zpow_add hx, map_mul]
  ring

theorem Monomialization.unit_mul {ψ e' : Ω} (he' : e' ∈ valuationCenter w B) (we' : w e' = 1) (h : Monomialization w C (valuationCenter w B) x ψ) :
    Monomialization w C (valuationCenter w B) x (e' * ψ) := by
  obtain ⟨γ, hγ, e, he, we, a, rfl⟩ := h
  exact ⟨γ, hγ, e' * e, center_mul he' he, by rw [map_mul, we', we, one_mul], a, by ring⟩

end

section
variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {C : Subfield Ω} {r s : ℕ}
  {x x' : Fin r → Ω} {W : Fin s → Ω} {θ : Ω} {π : C}

theorem ne_zero_of_isAdmissible (hx : ∀ i, x i ≠ 0) (hadm : IsAdmissible w C x π x') : ∀ i, x' i ≠ 0 := by
  obtain ⟨⟨c, hc, hx'⟩, -⟩ := hadm
  intro i
  rw [hx' i]
  exact div_ne_zero (hx i) ((map_ne_zero _).2 (hc i))

theorem isMonomial_of_isAdmissible (hadm : IsAdmissible w C x π x') (γ : C) (hγ : γ ≠ 0) (a : Fin r → ℤ) :
    Monomialization w C (LocalizedCoordinateRing w C π x' W θ) x' (algebraMap C Ω γ * ∏ i, x i ^ a i) := by
  obtain ⟨⟨c, hc, hx'⟩, -⟩ := hadm
  have hxi : ∀ i, x i = algebraMap C Ω (c i) * x' i := fun i => by
    have hne : algebraMap C Ω (c i) ≠ 0 := (map_ne_zero _).2 (hc i)
    rw [hx' i]
    field_simp
  refine ⟨γ * ∏ i, c i ^ a i, mul_ne_zero hγ (Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hc i)),
    1, one_mem_center, map_one w, a, ?_⟩
  simp only [hxi, mul_zpow, Finset.prod_mul_distrib, map_mul, map_prod, map_zpow₀, mul_one]
  ring

end

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.LocalUniformizationReduction
