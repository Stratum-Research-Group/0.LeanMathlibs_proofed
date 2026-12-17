import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.DerivationBases.CoordinateSystem
open scoped NNReal
open Polynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {L : IntermediateField k Ω} {n : ℕ} {τ τ₁ : Fin n → Ω} {E ρ : ℝ≥0} {d : Fin n → Derivation k L L}
  {p : ℕ}

theorem le_order (x : (Fin n → Fin p) → L) (a : Fin n → Fin p) :
    w ((x a : Ω) ^ p * monomial τ a) ≤ multiplicity w τ x :=
  Finset.le_sup (f := fun a => w ((x a : Ω) ^ p * monomial τ a)) (Finset.mem_univ a)

theorem coord_pow_sub_generator (hp : p.Prime) (hτ : ∀ i, τ₁ i ^ p = τ i) (x : (Fin n → Fin p) → L) :
    w (xCoord τ₁ x ^ p - yCoord τ x) ≤ w (p : Ω) * multiplicity w τ x := by
  have h1 : yCoord τ x = ∑ a, ((x a : Ω) * monomial τ₁ a) ^ p := by
    unfold yCoord
    exact Finset.sum_congr rfl fun a _ => by rw [mul_pow, monomial_pow hτ]
  rw [h1]
  refine valuation_sum_pow_sub_of_valuation_sub_eq_one hp Finset.univ _ fun a _ => ?_
  rw [← map_pow, mul_pow, monomial_pow hτ]
  exact le_order x a

section
variable [CharZero k] (hp : p.Prime) (hv : w (p : Ω) < 1) (G : GoodFrame w L τ E d)
  (hτ : ∀ i, τ₁ i ^ p = τ i) (hρ : ρ ^ 2 = w (p : Ω)) (hsm : E ^ constantSeq p n * ρ < 1)
include hp hv G hρ hsm

theorem order_le (x : (Fin n → Fin p) → L) : multiplicity w τ x ≤ E ^ baseConstant p n * w (yCoord τ x) := by
  refine Finset.sup_le fun a _ => ?_
  have h1 := G.exists_coordinateSystem.exponent_le hp (by simpa using hv) (by
    simpa using valuation_lt_of_small (j := n * (p - 1)) G.one_le hρ hsm (by unfold constantSeq linearConstant baseConstant; omega)) x a
  rw [restrictedValuation_apply, restrictedValuation_apply, G.coe_generator] at h1
  push_cast at h1
  rw [G.coe_monomial] at h1
  refine h1.trans ?_
  have := pow_le_pow_right₀ G.one_le (show n * (p - 1) ≤ baseConstant p n by unfold baseConstant; omega)
  gcongr

include hτ

theorem valuation_coord_pow_sub_generator_le (x : (Fin n → Fin p) → L) :
    w (xCoord τ₁ x ^ p - yCoord τ x) ≤ ρ * w (yCoord τ x) := by
  calc w (xCoord τ₁ x ^ p - yCoord τ x) ≤ w (p : Ω) * multiplicity w τ x := coord_pow_sub_generator hp hτ x
    _ ≤ w (p : Ω) * (E ^ baseConstant p n * w (yCoord τ x)) := by gcongr; exact order_le hp hv G hρ hsm x
    _ = w (p : Ω) * E ^ baseConstant p n * w (yCoord τ x) := by ring
    _ ≤ ρ * w (yCoord τ x) := by
        gcongr
        exact valuation_le_of_small G.one_le hρ hsm (by unfold constantSeq linearConstant; omega)

theorem valuation_coord_pow (x : (Fin n → Fin p) → L) : w (xCoord τ₁ x) ^ p = w (yCoord τ x) := by
  rw [← map_pow]
  have h1 := valuation_coord_pow_sub_generator_le hp hv G hτ hρ hsm x
  rcases eq_or_ne (w (yCoord τ x)) 0 with h0 | h0
  · rw [h0, mul_zero, nonpos_iff_eq_zero, map_eq_zero, sub_eq_zero] at h1
    rw [h1]
  · refine Valuation.map_eq_of_sub_lt w (lt_of_le_of_lt h1 ?_)
    calc ρ * w (yCoord τ x) < 1 * w (yCoord τ x) :=
          mul_lt_mul_of_pos_right (radius_lt_one G.one_le hsm) (pos_iff_ne_zero.2 h0)
      _ = w (yCoord τ x) := one_mul _

theorem algebraicIndependent_coords (x : (Fin n → Fin p) → L) (hx : xCoord τ₁ x = 0) : x = 0 := by
  have h1 := valuation_coord_pow hp hv G hτ hρ hsm x
  rw [hx, map_zero, zero_pow hp.ne_zero] at h1
  have h2 := order_le hp hv G hρ hsm x
  rw [← h1, mul_zero] at h2
  funext a
  have h3 := (le_order (w := w) (τ := τ) x a).trans h2
  rw [nonpos_iff_eq_zero, map_eq_zero, ← G.coe_monomial] at h3
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact Subtype.ext (by simpa using pow_eq_zero_iff hp.ne_zero |>.1 h4)
  · exact absurd (by exact_mod_cast h4) (monomial_ne_zero G.exists_coordinateSystem a)

theorem valuation_coord_pow_sub_generator_eq_radius (x : (Fin n → Fin p) → L) (hx : w (xCoord τ₁ x) ≤ 1) :
    w (xCoord τ₁ x ^ p - yCoord τ x) ≤ ρ := by
  refine (valuation_coord_pow_sub_generator_le hp hv G hτ hρ hsm x).trans ?_
  rw [← valuation_coord_pow hp hv G hτ hρ hsm x]
  exact mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hx)

theorem valuation_generator_sub_coord_pow_eq_radius (x : (Fin n → Fin p) → L) (hx : w (xCoord τ₁ x) ≤ 1) :
    w (yCoord τ x - xCoord τ₁ x ^ p) ≤ ρ := by
  rw [Valuation.map_sub_swap]; exact valuation_coord_pow_sub_generator_eq_radius hp hv G hτ hρ hsm x hx

theorem exists_adapted_coordinates (hG : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω))) (hS : ExistsSectionLift w p L E d)
    (hK : ExistsUniformConstant w p L τ d) : ExistsSemistableModelGlobally w p L τ τ₁ E ρ := by
  have hρ1 : ρ ≤ 1 := (radius_lt_one G.one_le hsm).le
  have hpρ : w (p : Ω) ≤ ρ := by
    simpa using valuation_le_of_small (j := 0) G.one_le hρ hsm (Nat.zero_le _)
  have A := valuation_coord_pow_sub_generator_eq_radius hp hv G hτ hρ hsm
  have B := valuation_generator_sub_coord_pow_eq_radius hp hv G hτ hρ hsm
  have W := valuation_coord_pow hp hv G hτ hρ hsm
  refine ⟨A, fun x x' hx hx' h => ?_, fun x hx => ?_, fun x x' x'' hx hx' h => ?_,
    fun x x' x'' hx hx' h => ?_, fun x => by rw [W], fun y hy hy1 => ?_⟩
  · have : yCoord τ x - yCoord τ x' = (yCoord τ x - xCoord τ₁ x ^ p) + (xCoord τ₁ x ^ p - xCoord τ₁ x' ^ p) +
        (xCoord τ₁ x' ^ p - yCoord τ x') := by ring
    rw [this]
    exact (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le (B x hx)
      (valuation_pow_sub_pow hp hx' hρ1 hpρ h))) (A x' hx'))
  · have := B x (by rw [hx, map_one])
    rwa [hx, one_pow] at this
  · have hx'' : w (xCoord τ₁ x'') ≤ 1 := by rw [h]; exact (w.map_add _ _).trans (max_le hx hx')
    have : yCoord τ x'' - (yCoord τ x + yCoord τ x') = (yCoord τ x'' - xCoord τ₁ x'' ^ p) +
        ((xCoord τ₁ x + xCoord τ₁ x') ^ p - (xCoord τ₁ x ^ p + xCoord τ₁ x' ^ p)) +
        ((xCoord τ₁ x ^ p - yCoord τ x) + (xCoord τ₁ x' ^ p - yCoord τ x')) := by rw [h]; ring
    rw [this]
    refine (w.map_add _ _).trans (max_le ((w.map_add _ _).trans (max_le (B x'' hx'') ?_))
      ((w.map_add _ _).trans (max_le (A x hx) (A x' hx'))))
    have := valuation_add_pow_sub hp (M := 1) hx hx'
    rw [one_pow, mul_one] at this
    exact this.trans hpρ
  · have hx'' : w (xCoord τ₁ x'') ≤ 1 := by rw [h, map_mul]; exact mul_le_one' hx hx'
    have : yCoord τ x'' - yCoord τ x * yCoord τ x' = (yCoord τ x'' - xCoord τ₁ x'' ^ p) +
        (xCoord τ₁ x ^ p * (xCoord τ₁ x' ^ p - yCoord τ x') + yCoord τ x' * (xCoord τ₁ x ^ p - yCoord τ x)) := by
      rw [h]; ring
    rw [this]
    refine (w.map_add _ _).trans (max_le (B x'' hx'') ((w.map_add _ _).trans (max_le ?_ ?_)))
    · rw [map_mul, map_pow]
      exact (mul_le_mul' (pow_le_one₀ zero_le hx) (A x' hx')).trans (by rw [one_mul])
    · rw [map_mul, ← W x']
      exact (mul_le_mul' (pow_le_one₀ zero_le hx') (A x hx)).trans (by rw [one_mul])
  · obtain ⟨x, hx1, hx2⟩ := G.exists_coordinateSystem.surjective hp (by simpa using hv) (shift_zero_comp hS) (isAlgClosedNontrivialCountableValued_of_subfield hG)
      (G.valuation_bound hK) (ρ := ρ) (by simpa using hρ) hsm ⟨y, hy⟩ hy1
    rw [restrictedValuation_apply] at hx2
    push_cast at hx2
    have hx3 : w (yCoord τ x - y) ≤ ρ := by
      rw [← G.coe_generator]; push_cast; exact hx2
    refine ⟨x, ?_, hx1, hx3⟩
    rw [← pow_le_one_iff hp.ne_zero, W]
    have : yCoord τ x = (yCoord τ x - y) + y := by ring
    rw [this]
    exact (w.map_add _ _).trans (max_le (hx3.trans hρ1) hy1)

end

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis
