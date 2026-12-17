import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.ChartSteps
import Desingularization.LogResolution.ValuationCharts.PositiveLatticeBasis
import Desingularization.LogResolution.ValuationCharts.PositiveBasisChange
open scoped NNReal IntermediateField
open Polynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PerronTransform
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts

variable {Ω : Type u} [Field Ω]

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem laurentMonomial_single (u : ι → Ω) (o : ι) : laurentMonomial u (Pi.single o 1) = u o := by
  unfold laurentMonomial
  rw [Finset.prod_eq_single o]
  · simp
  · intro i _ hi; simp [hi]
  · simp

theorem laurentMonomial_sub {u : ι → Ω} (hu : ∀ i, u i ≠ 0) (a c : ι → ℤ) :
    laurentMonomial u (a - c) = laurentMonomial u a * (laurentMonomial u c)⁻¹ := by
  unfold laurentMonomial
  rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.sub_apply, zpow_sub₀ (hu i), div_eq_mul_inv]

theorem laurentMonomial_zsmul (u : ι → Ω) (n : ℤ) (a : ι → ℤ) : laurentMonomial u (n • a) = laurentMonomial u a ^ n := by
  unfold laurentMonomial
  rw [← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_comm, zpow_mul]

end

theorem laurentMonomial_option_elim {r : ℕ} (U₀ : Ω) (x : Fin r → Ω) (a : Option (Fin r) → ℤ) :
    laurentMonomial (fun o => Option.elim o U₀ x) a = U₀ ^ a none * ∏ i, x i ^ a (some i) := by
  unfold laurentMonomial; rw [Fintype.prod_option]; rfl

theorem laurentMonomial_sum_fin_one {r : ℕ} (f : Fin r ⊕ Fin 1 → Ω) (a : Fin r ⊕ Fin 1 → ℤ) :
    laurentMonomial f a = (∏ k, f (.inl k) ^ a (.inl k)) * f (.inr 0) ^ a (.inr 0) := by
  unfold laurentMonomial; rw [Fintype.prod_sum_type, Fin.prod_univ_one]

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.PerronTransform

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable {p : ℕ} [Fact p.Prime]

section
variable {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}

theorem restrict_localization_unit_eq_one {κ : Subfield Ω} {l : IntermediateField κ Ω} (S : CoordinateChart p w κ l) (e : S.Sˣ) :
    Desingularization.restrict w l ((e : S.S) : l) = 1 := by
  obtain ⟨_, _, _, hle, _, _, _⟩ := S.regm
  have h1 := hle (e : S.S)
  have h2 := hle ((e⁻¹ : S.Sˣ) : S.S)
  have h3 : Desingularization.restrict w l ((e : S.S) : l) * Desingularization.restrict w l (((e⁻¹ : S.Sˣ) : S.S) : l) = 1 := by
    rw [← map_mul]
    have : ((e : S.S) : l) * (((e⁻¹ : S.Sˣ) : S.S) : l) = 1 := by
      rw [← Subalgebra.coe_mul, Units.mul_inv, Subalgebra.coe_one]
    rw [this, map_one]
  by_contra hne
  have hlt : Desingularization.restrict w l ((e : S.S) : l) < 1 := lt_of_le_of_ne h1 hne
  have := mul_lt_one_of_nonneg_of_lt_one_left zero_le hlt h2
  rw [h3] at this
  exact lt_irrefl _ this

theorem multiplicativelyIndependentValues_boundary {κ : Subfield Ω} {l : IntermediateField κ Ω} (S : CoordinateChart p w κ l) :
    Desingularization.MultiplicativelyIndependentValues w (S.boundary p w) := by
  obtain ⟨-, hVI, -⟩ := S.chart
  refine ⟨fun i h => hVI.1 i ?_, fun a ha => hVI.2 a ha⟩
  apply Subtype.ext
  exact h

theorem valuation_boundary_lt_one {κ : Subfield Ω} {l : IntermediateField κ Ω} (S : CoordinateChart p w κ l) (i) :
    w (S.boundary p w i) < 1 := by
  obtain ⟨_, _, _, _, hmax, hspan, _⟩ := S.regm
  have : (Fin.append S.x S.y (Fin.castAdd S.c i)) ∈ IsLocalRing.maximalIdeal S.S := by
    rw [← hspan]; exact Ideal.subset_span ⟨_, rfl⟩
  rw [Fin.append_left] at this
  exact (hmax _).1 this

theorem exists_valuation_eq_boundary_monomial_of_isMonomialInChart {κ : Subfield Ω} {l : IntermediateField κ Ω} (S : CoordinateChart p w κ l) (g : Ω)
    (hg : IsMonomialInChart p w S g) : ∃ m : Fin (Desingularization.rationalRank (Desingularization.restrict w l)) → ℤ, w g = w (∏ i, S.boundary p w i ^ m i) := by
  obtain ⟨gl, rfl, e, m, hm⟩ := hg
  refine ⟨m, ?_⟩
  have hu := restrict_localization_unit_eq_one S e
  have : w (gl : Ω) = Desingularization.restrict w l gl := rfl
  rw [this, hm, map_mul, hu, one_mul, map_prod]
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_zpow₀, map_zpow₀]
  rfl

theorem valuation_pow_sub_unit_lt_one_of_monomial_approx {r : ℕ} (x : Fin r → Ω) (hx : Desingularization.MultiplicativelyIndependentValues w x) (U₀ a₀ ζ g : Ω) (e t : ℕ) (ν m : Fin r → ℤ)
    (hζ : ζ = U₀ ^ e / ∏ i, x i ^ ν i) (hζ1 : w ζ = 1)
    (hsmall : w (U₀ ^ (e * t) - a₀) < w (U₀ ^ (e * t)))
    (ha : a₀ = g * ∏ i, x i ^ m i) (hg : w g = 1) : w (ζ ^ t - g) < 1 := by
  have hXne : (∏ i, x i ^ ν i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hx.1 i)
  have hwX : w (∏ i, x i ^ ν i) ≠ 0 := (map_ne_zero w).2 hXne
  have hwe : w (U₀ ^ e) = w (∏ i, x i ^ ν i) := by
    rw [hζ, map_div₀, div_eq_one_iff_eq hwX] at hζ1; exact hζ1
  have hwa : w a₀ = w (U₀ ^ (e * t)) := by
    have h2 : a₀ = U₀ ^ (e * t) + (-(U₀ ^ (e * t) - a₀)) := by ring
    rw [h2, Valuation.map_add_eq_of_lt_left _ (by rwa [Valuation.map_neg])]
  have hq : w (U₀ ^ (e * t)) = w (∏ i, x i ^ ν i) ^ t := by rw [pow_mul, map_pow, hwe]
  have hxt : ∀ i, x i ^ ((t : ℤ) * ν i) = (x i ^ ν i) ^ t := fun i => by
    rw [mul_comm, zpow_mul, zpow_natCast]
  have hm : ∀ i, m i = t * ν i := by
    have h1 : w (∏ i, x i ^ m i) = w (∏ i, x i ^ ((t : ℤ) * ν i)) := by
      rw [Finset.prod_congr rfl fun i _ => hxt i, Finset.prod_pow, map_pow, ← hq, ← hwa, ha, map_mul, hg,
        one_mul]
    have h2 : ∏ i, w (x i) ^ (fun i => m i - t * ν i) i = 1 := by
      simp only []
      rw [Finset.prod_congr rfl fun i _ => zpow_sub₀ ((map_ne_zero w).2 (hx.1 i)) _ _, Finset.prod_div_distrib]
      rw [map_prod, map_prod] at h1
      simp only [map_zpow₀] at h1
      rw [h1, div_self]
      exact Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ ((map_ne_zero w).2 (hx.1 i))
    have h3 := hx.2 _ h2
    intro i
    have := congrFun h3 i
    simp only [Pi.zero_apply] at this
    omega
  have hXt : (∏ i, x i ^ m i) = (∏ i, x i ^ ν i) ^ t := by
    rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun i _ => by rw [hm i, hxt i]
  have hg' : g = a₀ / (∏ i, x i ^ ν i) ^ t := by
    rw [ha, hXt, mul_div_assoc, div_self (pow_ne_zero _ hXne), mul_one]
  have hz : ζ ^ t = U₀ ^ (e * t) / (∏ i, x i ^ ν i) ^ t := by rw [hζ, div_pow, pow_mul]
  rw [hz, hg', ← sub_div, map_div₀, map_pow, ← hq]
  exact (div_lt_one (lt_of_le_of_lt zero_le hsmall)).2 hsmall

end
end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
