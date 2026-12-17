import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.DerivationBases.IntegralCoordinates
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {L : IntermediateField k Ω} {n : ℕ} {τ τ₁ : Fin n → Ω} {E ρ : ℝ≥0} {d : Fin n → Derivation k L L}
  {p : ℕ}

section
variable [CharZero k] (hp : p.Prime) (hv : w (p : Ω) < 1) (G : GoodFrame w L τ E d)
  (hρ : ρ ^ 2 = w (p : Ω)) (hsm : E ^ constantSeq p n * ρ < 1)
include hp hv G hρ hsm

theorem exponent_spec : valuationOn w L (p : L) * E ≤ 1 := by
  have := valuation_le_of_small (j := 1) G.one_le hρ hsm (by unfold constantSeq; omega)
  rw [pow_one] at this
  simpa using this.trans (radius_lt_one G.one_le hsm).le

theorem order_coordDerivation_le (i : Fin n) (x : (Fin n → Fin p) → L) : multiplicity w τ (derivX d i x) ≤ multiplicity w τ x := by
  refine Finset.sup_le fun a _ => le_trans ?_ (le_order x a)
  rw [map_mul, map_mul, map_pow, map_pow]
  gcongr
  exact G.exists_coordinateSystem.valuation_coordDerivation_le (exponent_spec hp hv G hρ hsm) i x a

theorem valuation_generatorDerivation_le (i : Fin n) (x : (Fin n → Fin p) → L) (y : L) (hy : (y : Ω) = yCoord τ x) :
    w (yCoord τ (derivX d i x) - ((d i y : L) : Ω)) ≤ w (p : Ω) * E * multiplicity w τ x := by
  have hy' : y = ∑ a, x a ^ p * monomial G.parameter a := Subtype.ext (by rw [hy, G.coe_generator])
  have := G.exists_coordinateSystem.derivation_generator (exponent_spec hp hv G hρ hsm) hp i x (m := multiplicity w τ x) (fun a => by
    have := le_order (w := w) (τ := τ) x a
    rw [← G.coe_monomial] at this
    simpa using this)
  rw [← hy', restrictedValuation_apply] at this
  push_cast at this
  rw [← G.coe_generator]
  push_cast
  simpa using this

theorem exponentBound_le (x : (Fin n → Fin p) → L) :
    w (p : Ω) * E * multiplicity w τ x ≤ w (p : Ω) * E ^ constantSeq p n * w (yCoord τ x) := by
  calc w (p : Ω) * E * multiplicity w τ x ≤ w (p : Ω) * E * (E ^ baseConstant p n * w (yCoord τ x)) := by
        gcongr; exact order_le hp hv G hρ hsm x
    _ = w (p : Ω) * E ^ (baseConstant p n + 1) * w (yCoord τ x) := by rw [pow_succ]; ring
    _ ≤ w (p : Ω) * E ^ constantSeq p n * w (yCoord τ x) := by
        have := pow_le_pow_right₀ G.one_le (show baseConstant p n + 1 ≤ constantSeq p n by unfold constantSeq linearConstant; omega)
        gcongr

theorem valuation_derivation_bound (hτ : ∀ i, τ₁ i ^ p = τ i) : SemistableModelUnique w p L τ τ₁ E d := by
  intro E₁ hE₁
  have hΩ : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have hpΩ : (p : Ω) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  choose D₁ hD₁ using fun i => adjoinField_ext (τ₁ := τ₁) hp.pos G.mem hτ (d i)
  have hτ0 : ∀ j, τ₁ j ≠ 0 := by
    intro j h
    have h' := G.exists_coordinateSystem.parameter_ne_zero j
    apply h'
    apply Subtype.ext
    show τ j = 0
    rw [← hτ, h, zero_pow hp.ne_zero]
  have hsmul : ∀ (i : Fin n) (z : sumNorm L τ₁),
      ((((p : k) • D₁ i) z : sumNorm L τ₁) : Ω) = (p : Ω) * ((D₁ i z : sumNorm L τ₁) : Ω) := by
    intro i z
    rw [Derivation.smul_apply, Algebra.smul_def, map_natCast]
    push_cast
    rfl
  have h1 : ∀ (i : Fin n) (h : L) (h' : sumNorm L τ₁), (h' : Ω) = h →
      ((((p : k) • D₁ i) h' : sumNorm L τ₁) : Ω) = (p : Ω) * ((d i h : L) : Ω) := by
    intro i h h' hh
    rw [hsmul, hD₁ i h h' hh]
  have h2 : ∀ i j : Fin n, ((p : k) • D₁ i) (parameter L τ₁ j) = if i = j then parameter L τ₁ j else 0 := by
    intro i j
    apply Subtype.ext
    rw [hsmul]
    have e : parameter L τ₁ j ^ p = lift τ₁ (G.parameter j) := Subtype.ext (by push_cast; exact hτ j)
    have e2 := congrArg (fun z : sumNorm L τ₁ => (z : Ω)) (congrArg (D₁ i) e)
    simp only [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at e2
    rw [hD₁ i (G.parameter j) (lift τ₁ (G.parameter j)) rfl, G.dual i j (G.parameter j) rfl] at e2
    push_cast at e2
    have e3 : ((parameter L τ₁ j : sumNorm L τ₁) : Ω) = τ₁ j := rfl
    rw [e3] at e2
    have e4 : τ₁ j ^ (p - 1) ≠ 0 := pow_ne_zero _ (hτ0 j)
    apply mul_left_cancel₀ e4
    split_ifs at e2 ⊢ with hij
    · rw [e3, ← pow_succ, Nat.sub_add_cancel hp.pos, hτ, ← e2]; ring
    · push_cast
      rw [mul_zero, ← e2]; ring
  have C := coord_eq (d := d) (fun i => (p : k) • D₁ i) h1 h2
  have W := fun x => valuation_coord_pow (τ₁ := τ₁) hp hv G hτ hρ hsm x
  have hE₁1 : 1 ≤ E₁ := by
    rw [← one_le_pow_iff hp.ne_zero, hE₁]; exact G.one_le
  have main : ∀ (i : Fin n) (x : (Fin n → Fin p) → L) (z : sumNorm L τ₁) (y : L), (z : Ω) = xCoord τ₁ x →
      (y : Ω) = yCoord τ x →
      w (((((p : k) • D₁ i) z : sumNorm L τ₁) : Ω) ^ p - ((d i y : L) : Ω)) ≤
        w (p : Ω) * E ^ constantSeq p n * w (y : Ω) := by
    intro i x z y hz hy
    rw [C i x z hz, hy]
    refine le_trans ?_ (exponentBound_le hp hv G hρ hsm x)
    have : xCoord τ₁ (derivX d i x) ^ p - ((d i y : L) : Ω) =
        (xCoord τ₁ (derivX d i x) ^ p - yCoord τ (derivX d i x)) + (yCoord τ (derivX d i x) - ((d i y : L) : Ω)) := by ring
    rw [this]
    refine (w.map_add _ _).trans (max_le ?_ (valuation_generatorDerivation_le hp hv G hρ hsm i x y hy))
    calc w (xCoord τ₁ (derivX d i x) ^ p - yCoord τ (derivX d i x)) ≤ w (p : Ω) * multiplicity w τ (derivX d i x) :=
          coord_pow_sub_generator hp hτ _
      _ ≤ w (p : Ω) * 1 * multiplicity w τ x := by
          rw [mul_one]; gcongr; exact order_coordDerivation_le hp hv G hρ hsm i x
      _ ≤ w (p : Ω) * E * multiplicity w τ x := by gcongr; exact G.one_le
  refine ⟨fun i => (p : k) • D₁ i, ⟨hE₁1, root_mem_adjoinField, fun i => ?_, fun i => ?_, fun i j t ht => ?_,
    fun i z => ?_, fun i j z => ?_⟩, h1, main⟩
  · rw [← pow_le_one_iff hp.ne_zero, ← map_pow, hτ]; exact G.le_one i
  · rw [← one_le_pow_iff hp.ne_zero, mul_pow, hE₁, ← map_pow, hτ]; exact G.ge i
  · have : t = parameter L τ₁ j := Subtype.ext ht
    rw [this, h2]
    split_ifs <;> rfl
  · obtain ⟨x, hx⟩ := span_eq_adjoinField hp.pos G.mem hτ z z.2
    have hyL : yCoord τ x ∈ L := by rw [← G.coe_generator]; exact Subtype.mem _
    have hm := main i x z ⟨yCoord τ x, hyL⟩ hx rfl
    refine le_of_pow_le_pow_left₀ hp.ne_zero zero_le ?_
    rw [mul_pow, hE₁, hx, W x, ← map_pow]
    have : ((((p : k) • D₁ i) z : sumNorm L τ₁) : Ω) ^ p =
        (((((p : k) • D₁ i) z : sumNorm L τ₁) : Ω) ^ p - ((d i ⟨yCoord τ x, hyL⟩ : L) : Ω)) +
          ((d i ⟨yCoord τ x, hyL⟩ : L) : Ω) := by ring
    rw [this]
    refine (w.map_add _ _).trans (max_le (hm.trans ?_) (G.bound i _))
    gcongr
    exact (valuation_lt_of_small G.one_le hρ hsm le_rfl).le.trans G.one_le
  · obtain ⟨x, hx⟩ := span_eq_adjoinField hp.pos G.mem hτ z z.2
    apply Subtype.ext
    rw [C i _ _ (C j x z hx), C j _ _ (C i x z hx), G.exists_coordinateSystem.coordDerivation_comm]

end

theorem valuation_bound_of_coordinateSystem : ExistsSemistableReductionOfFrame.{u} := by
  intro k Ω _ _ _ _ w p hp hG hv L n τ τ₁ E ρ d G hτ hρ hsm hS hK
  exact ⟨⟨span_eq_adjoinField hp.out.pos G.mem hτ, algebraicIndependent_coords hp.out hv G hτ hρ hsm, fun x =>
    ⟨order_le hp.out hv G hρ hsm x, coord_pow_sub_generator hp.out hτ x, valuation_coord_pow hp.out hv G hτ hρ hsm x⟩⟩,
    exists_adapted_coordinates hp.out hv G hτ hρ hsm hG hS hK, valuation_derivation_bound hp.out hv G hρ hsm hτ⟩

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis
