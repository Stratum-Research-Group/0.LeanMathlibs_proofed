import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.ChartReduction
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ChartExpansion.ChartReduction
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem eq_ratio {ι : Type} [Fintype ι] {x : ι → Ω} (hx : ∀ i, x i ≠ 0) {u v v' : Ω} (hu : u ≠ 0)
    (hv' : v' ≠ 0) {γ γ' : k} (hγ' : γ' ≠ 0) (a a' : ι → ℤ) (j j' : ℕ) :
    v * (algebraMap k Ω γ * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x a) * u ^ j / (v' * (algebraMap k Ω γ' * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x a') * u ^ j') =
      v / v' * (algebraMap k Ω (γ / γ') * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x (a - a') * u ^ ((j : ℤ) - j')) := by
  have h1 : Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x (a - a') = Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x a / Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x a' := by
    rw [sub_eq_add_neg, monomial_add hx, Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial_neg, div_eq_mul_inv]
  have hm : Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x a' ≠ 0 := monomial_ne_zero hx a'
  have hg : algebraMap k Ω γ' ≠ 0 := (_root_.map_ne_zero _).2 hγ'
  rw [h1, map_div₀, zpow_sub₀ hu, zpow_natCast, zpow_natCast]
  field_simp

theorem form_eq {l : IntermediateField k Ω} (S : MonomialChart w l) {φ : Polynomial Ω} {u ζ x0' : Ω} {x' : Fin S.r → Ω}
    {ϖ : k} {e j0 n : ℕ} (γf : ℕ → k) (vf : ℕ → Ω) (af : ℕ → Fin S.r → ℤ) (hζ1 : w ζ = 1)
    (hdom : ∀ m ∈ φ.support, w (φ.coeff m * u ^ m) ≤ w (φ.coeff j0 * u ^ j0)) (hpos : 0 < w (φ.coeff j0 * u ^ j0))
    (hn : φ.coeff n ≠ 0) (hγn : γf n ≠ 0) (hγJ : γf j0 ≠ 0) (hvR : vf n / vf j0 ∈ S.R) (hvw : w (vf n / vf j0) = 1)
    (hratio : φ.coeff n * u ^ n / (φ.coeff j0 * u ^ j0) =
      vf n / vf j0 * (algebraMap k Ω (γf n / γf j0) * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial S.x (af n - af j0) * u ^ ((n : ℤ) - j0)))
    (hwratio : w (algebraMap k Ω (γf n / γf j0) * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial S.x (af n - af j0) * u ^ ((n : ℤ) - j0)) =
      w (φ.coeff n * u ^ n) / w (φ.coeff j0 * u ^ j0))
    (htor : ∃ (γ' : k) (α : Fin S.r → ℤ) (β : ℤ), γ' ≠ 0 ∧
      Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial S.x (af n - af j0) * u ^ ((n : ℤ) - j0) = algebraMap k Ω γ' * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x' α * ζ ^ β ∧
      ((∃ c : k, c ≠ 0 ∧ w (Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial S.x (af n - af j0) * u ^ ((n : ℤ) - j0)) = w (algebraMap k Ω c)) →
        α = 0 ∧ ((n : ℤ) - j0) = e * β))
    (hΛ : w (φ.coeff n * u ^ n) < w (φ.coeff j0 * u ^ j0) → ∃ (γ'' : k) (α' : Fin S.r → ℤ) (β' : ℤ), γ'' ≠ 0 ∧
      algebraMap k Ω (γf n / γf j0) * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial S.x (af n - af j0) * u ^ ((n : ℤ) - j0) =
        algebraMap k Ω γ'' * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x' α' * ζ ^ β' ∧
      ∃ g ∈ PositiveTypeCondition (k := k) w x0' x', algebraMap k Ω γ'' * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x' α' = algebraMap k Ω ϖ * g) :
    ∃ v ∈ S.R, ∃ (γ : k) (α : Fin S.r → ℤ) (β : ℤ), γ ≠ 0 ∧ w v = 1 ∧
      φ.coeff n * u ^ n / (φ.coeff j0 * u ^ j0) = v * (algebraMap k Ω γ * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x' α * ζ ^ β) ∧
      ((∃ g ∈ PositiveTypeCondition (k := k) w x0' x', algebraMap k Ω γ * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial x' α = algebraMap k Ω ϖ * g) ∨
        (α = 0 ∧ w (algebraMap k Ω γ) = 1 ∧ (n : ℤ) - j0 = e * β)) := by
  by_cases hlt : w (φ.coeff n * u ^ n) < w (φ.coeff j0 * u ^ j0)
  · obtain ⟨γ'', α', β', hγ'', heq', hTp⟩ := hΛ hlt
    refine ⟨_, hvR, γ'', α', β', hγ'', hvw, ?_, Or.inl hTp⟩
    rw [hratio]
    exact congrArg (fun t => vf n / vf j0 * t) heq'
  · have heq1 : w (φ.coeff n * u ^ n) = w (φ.coeff j0 * u ^ j0) :=
      le_antisymm (hdom n (Polynomial.mem_support_iff.2 hn)) (not_lt.1 hlt)
    have hw1' : w (algebraMap k Ω (γf n / γf j0) * Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial S.x (af n - af j0) * u ^ ((n : ℤ) - j0)) = 1 := by
      rw [hwratio, heq1, div_self hpos.ne']
    obtain ⟨γ2, α2, β2, hγ2, heq2, hone2⟩ := htor
    have hwm : w (Desingularization.SemistableReduction.RegularModels.LocalUniformization.monomial S.x (af n - af j0) * u ^ ((n : ℤ) - j0)) = w (algebraMap k Ω (γf j0 / γf n)) := by
      rw [mul_assoc, map_mul] at hw1'
      rw [← inv_div, map_inv₀, map_inv₀]
      exact eq_inv_of_mul_eq_one_right hw1'
    obtain ⟨hα2, hn2⟩ := hone2 ⟨_, div_ne_zero hγJ hγn, hwm⟩
    have hw2 : w (algebraMap k Ω γ2) = w (algebraMap k Ω (γf j0 / γf n)) := by
      rw [← hwm, heq2, hα2, monomial_zero, mul_one, map_mul, map_zpow₀, hζ1, one_zpow, mul_one]
    have hcc1 : γf n / γf j0 * (γf j0 / γf n) = 1 := by field_simp
    refine ⟨_, hvR, γf n / γf j0 * γ2, α2, β2, mul_ne_zero (div_ne_zero hγn hγJ) hγ2, hvw, ?_,
      Or.inr ⟨hα2, ?_, hn2⟩⟩
    · rw [hratio, map_mul]
      linear_combination (vf n / vf j0 * algebraMap k Ω (γf n / γf j0)) * heq2
    · rw [map_mul, map_mul, hw2, ← map_mul, ← map_mul, hcc1, map_one, map_one]

end Desingularization.SemistableReduction.RegularModels.ChartExpansion.ChartReduction
