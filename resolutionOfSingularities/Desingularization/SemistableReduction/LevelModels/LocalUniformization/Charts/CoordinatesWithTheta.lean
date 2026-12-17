import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.MvPolynomialDerivations
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GaussExtensionProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section

open scoped NNReal
open MvPolynomial Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

universe u

namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.IntegralPolynomialSystems

variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω}

theorem logScale_mem_ring (C : ValuationChart w K) (i : C.CoordinateIndex) : C.logScale i ∈ C.R := by
  rcases i with i | i
  · exact (C.x_mem i).1
  · simp only [ValuationChart.logScale, Sum.elim_inr]; exact C.R.one_mem

theorem prod_boundaryCoord_pow_ne_zero (C : ValuationChart w K) (a : Fin C.r → ℕ) : ∏ l, C.x l ^ a l ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (C.boundaryCoord_ne_zero l)

theorem exists_coord_factorization_of_isRefinedBy (hM : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.MonomialProperties k Ω w) {C C' : ValuationChart w K} (hle : C.R ≤ C'.R) (hLE : C.IsRefinedBy C')
    (i : C.CoordinateIndex) : ∃ (γ : k) (u : Ω) (a0 : ℕ) (a : Fin C'.r → ℕ), γ ≠ 0 ∧ u ∈ C'.R ∧
      C.coord i = algebraMap k Ω γ * u * C'.x0 ^ a0 * ∏ l, C'.x l ^ a l ∧
      C.logScale i / (algebraMap k Ω γ * C'.x0 ^ a0 * ∏ l, C'.x l ^ a l) ∈ C'.R ∧
      w (C.logScale i / (algebraMap k Ω γ * C'.x0 ^ a0 * ∏ l, C'.x l ^ a l)) = 1 := by
  rcases i with l | i
  · obtain ⟨γ, hγ, e, he, he1, b, hb⟩ := hLE.2 l
    set m : ℕ := ∑ j, (b j).natAbs with hm
    have hbm : ∀ j, 0 ≤ b j + m := fun j => by
      have : (b j).natAbs ≤ m :=
        Finset.single_le_sum (f := fun j => (b j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      omega
    have hπ : algebraMap k Ω C'.π ≠ 0 := (map_ne_zero _).2 C'.pi_ne
    have hx0 : C'.x0 ≠ 0 := fun h => by
      have := C'.prod_eq; rw [h, zero_mul] at this; exact hπ this.symm
    have hQ : ∏ l, C'.x l ^ (b l + m).toNat = (∏ l, C'.x l ^ b l) * (∏ l, C'.x l) ^ m := by
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← zpow_natCast, Int.toNat_of_nonneg (hbm j), zpow_add₀ (C'.boundaryCoord_ne_zero j), zpow_natCast]
    have hkey : ∏ l, C'.x l ^ b l =
        (algebraMap k Ω C'.π ^ m)⁻¹ * (C'.x0 ^ m * ∏ l, C'.x l ^ (b l + m).toNat) := by
      rw [eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ hπ), hQ, ← C'.prod_eq]; ring
    have hγ' : γ * (C'.π ^ m)⁻¹ ≠ 0 := mul_ne_zero hγ (inv_ne_zero (pow_ne_zero _ C'.pi_ne))
    have hD : algebraMap k Ω (γ * (C'.π ^ m)⁻¹) * C'.x0 ^ m * ∏ l, C'.x l ^ (b l + m).toNat ≠ 0 :=
      mul_ne_zero (mul_ne_zero ((map_ne_zero _).2 hγ') (pow_ne_zero _ hx0)) (prod_boundaryCoord_pow_ne_zero C' _)
    have hx : C.x l = algebraMap k Ω (γ * (C'.π ^ m)⁻¹) * e * C'.x0 ^ m * ∏ l, C'.x l ^ (b l + m).toNat := by
      rw [hb, hkey, map_mul, map_inv₀, map_pow]; ring
    have hu : C.x l / (algebraMap k Ω (γ * (C'.π ^ m)⁻¹) * C'.x0 ^ m * ∏ l, C'.x l ^ (b l + m).toNat) = e := by
      rw [hx, show ∀ A B X Q : Ω, A * B * X * Q = B * (A * X * Q) from fun _ _ _ _ => by ring,
        mul_div_assoc, div_self hD, mul_one]
    refine ⟨γ * (C'.π ^ m)⁻¹, e, m, fun j => (b j + m).toNat, hγ', he, hx, ?_, ?_⟩
    · show C.x l / _ ∈ C'.R; rw [hu]; exact he
    · show w (C.x l / _) = 1; rw [hu]; exact he1
  · refine ⟨1, C.coord (.inr i), 0, 0, one_ne_zero, hle (C.coord_mem _), by simp, by simp [ValuationChart.logScale], by simp [ValuationChart.logScale]⟩

variable {F : Type u} [Field F] [Algebra k F] (v : Valuation F ℝ≥0)

theorem valuation_apply_eq_one_of_mul_eq_one {R : Subalgebra (groundValuationRing k w) Ω} (P : R →ₐ[(groundValuationRing k w)] F) (hP1 : ∀ f, v (P f) ≤ 1) (f g : R) (hfg : f * g = 1) :
    v (P f) = 1 := by
  have : v (P f) * v (P g) = 1 := by rw [← map_mul, ← map_mul, hfg, map_one, map_one]
  exact (Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.NewtonIteration.eq_one_and_eq_one_of_mul_eq_one (hP1 f) (hP1 g) this).1

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.IntegralPolynomialSystems
