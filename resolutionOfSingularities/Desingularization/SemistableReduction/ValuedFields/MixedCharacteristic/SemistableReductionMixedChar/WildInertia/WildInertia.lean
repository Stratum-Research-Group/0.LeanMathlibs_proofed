import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.WildInertia.SolvableGroup
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.BinomialValuationBounds.Basic
open scoped NNReal commutatorElement
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.FieldTowers

variable {K M : Type*} [Field K] [Field M] [Algebra K M] (v : Valuation M ℝ≥0)

def wildInertia (hD : ∀ (σ : M ≃ₐ[K] M) (x : M), v (σ x) = v x) : Subgroup (M ≃ₐ[K] M) where
  carrier := {σ | ∀ x : M, x ≠ 0 → v (σ x - x) < v x}
  one_mem' := fun x hx => by
    simp only [AlgEquiv.one_apply, sub_self, map_zero]
    exact pos_iff_ne_zero.2 ((Valuation.ne_zero_iff v).2 hx)
  mul_mem' := fun {σ τ} hσ hτ x hx => by
    have e : (σ * τ) x - x = σ (τ x - x) + (σ x - x) := by
      rw [AlgEquiv.mul_apply, map_sub]; ring
    rw [e]
    exact Valuation.map_add_lt v (by rw [hD]; exact hτ x hx) (hσ x hx)
  inv_mem' := fun {σ} hσ x hx => by
    have e : v (σ⁻¹ x - x) = v (σ x - x) := by
      rw [← hD σ (σ⁻¹ x - x), map_sub, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply,
        Valuation.map_sub_swap]
    rw [e]; exact hσ x hx

variable {v}

theorem commutator_lt (hD : ∀ (σ : M ≃ₐ[K] M) (x : M), v (σ x) = v x)
    (hI : ∀ (σ : M ≃ₐ[K] M) (x : M), v x ≤ 1 → v (σ x - x) < 1) (σ τ : M ≃ₐ[K] M) {x : M} (hx : x ≠ 0) :
    v (σ (τ x) - τ (σ x)) < v x := by
  have hvx : 0 < v x := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff v).2 hx)
  set a := σ x / x with ha
  set b := τ x / x with hb
  have hva : v a = 1 := by rw [ha, map_div₀, hD, div_self hvx.ne']
  have hvb : v b = 1 := by rw [hb, map_div₀, hD, div_self hvx.ne']
  have hσx : σ x = a * x := by rw [ha, div_mul_cancel₀ _ hx]
  have hτx : τ x = b * x := by rw [hb, div_mul_cancel₀ _ hx]
  have e : σ (τ x) - τ (σ x) = ((σ b - b) * a - (τ a - a) * b) * x := by
    rw [hτx, hσx, map_mul, map_mul, hτx, hσx]; ring
  rw [e, map_mul]
  have h1 : v ((σ b - b) * a - (τ a - a) * b) < 1 := by
    refine Valuation.map_sub_lt v ?_ ?_
    · rw [map_mul, hva, mul_one]; exact hI σ b hvb.le
    · rw [map_mul, hvb, mul_one]; exact hI τ a hva.le
  calc _ < 1 * v x := mul_lt_mul_of_pos_right h1 hvx
    _ = v x := one_mul _

theorem commutator_le_wildInertia (hD : ∀ (σ : M ≃ₐ[K] M) (x : M), v (σ x) = v x)
    (hI : ∀ (σ : M ≃ₐ[K] M) (x : M), v x ≤ 1 → v (σ x - x) < 1) :
    commutator (M ≃ₐ[K] M) ≤ wildInertia v hD := by
  rw [commutator_def, Subgroup.commutator_le]
  intro σ _ τ _ y hy
  set x := σ⁻¹ (τ⁻¹ y) with hx
  have hy' : y = τ (σ x) := by
    rw [hx, ← AlgEquiv.mul_apply σ, mul_inv_cancel, AlgEquiv.one_apply, ← AlgEquiv.mul_apply τ, mul_inv_cancel,
      AlgEquiv.one_apply]
  have hx0 : x ≠ 0 := by
    intro h; rw [h, map_zero, map_zero] at hy'; exact hy hy'
  have e : ⁅σ, τ⁆ y = σ (τ x) := by
    rw [commutatorElement_def, hx]; simp only [AlgEquiv.mul_apply]
  rw [e]
  calc v (σ (τ x) - y) = v (σ (τ x) - τ (σ x)) := by rw [← hy']
    _ < v x := commutator_lt hD hI σ τ hx0
    _ = v (τ (σ x)) := ((hD τ (σ x)).trans (hD σ x)).symm
    _ = v y := congrArg v hy'.symm

theorem wildInertia_eq_bot {p : ℕ} (hp : p.Prime) (hp1 : v (p : M) < 1) (hD : ∀ (σ : M ≃ₐ[K] M) (x : M), v (σ x) = v x)
    {τ : M ≃ₐ[K] M} (hτ : τ ∈ wildInertia v hD) {m : ℕ} (hm : ¬ p ∣ m) (h1 : τ ^ m = 1) : τ = 1 := by
  ext y
  rw [AlgEquiv.one_apply]
  by_contra hne
  set x := τ y - y with hx
  have hx0 : x ≠ 0 := sub_ne_zero.2 hne
  have hsum : ∀ n : ℕ, ∑ i ∈ Finset.range n, (τ ^ i) x = (τ ^ n) y - y := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, hx, map_sub, ← AlgEquiv.mul_apply, ← pow_succ]; ring
  have h0 : ∑ i ∈ Finset.range m, (τ ^ i) x = 0 := by rw [hsum, h1, AlgEquiv.one_apply, sub_self]
  have e : (m : M) * x = - ∑ i ∈ Finset.range m, ((τ ^ i) x - x) := by
    rw [Finset.sum_sub_distrib, h0]; simp
  have hlt : v (∑ i ∈ Finset.range m, ((τ ^ i) x - x)) < v x :=
    Valuation.map_sum_lt v ((Valuation.ne_zero_iff v).2 hx0) fun i _ => (Subgroup.pow_mem _ hτ i) x hx0
  have : v ((m : M) * x) = v x := by rw [map_mul, Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.RootCloseness.valuation_natCast_eq_one v hp hp1 hm, one_mul]
  rw [e, Valuation.map_neg] at this
  exact hlt.ne this

theorem isPGroup_wildInertia [Finite (M ≃ₐ[K] M)] {p : ℕ} (hp : p.Prime) (hp1 : v (p : M) < 1)
    (hD : ∀ (σ : M ≃ₐ[K] M) (x : M), v (σ x) = v x) : IsPGroup p (wildInertia v hD) := by
  intro σ
  obtain ⟨e, m, hm, hn⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos (σ : M ≃ₐ[K] M)).ne' p hp.ne_one
  refine ⟨e, Subtype.ext ?_⟩
  rw [Subgroup.coe_pow, Subgroup.coe_one]
  refine wildInertia_eq_bot hp hp1 hD (Subgroup.pow_mem _ σ.2 _) hm ?_
  rw [← pow_mul, ← hn, pow_orderOf_eq_one]

theorem isSolvable_inertia [Finite (M ≃ₐ[K] M)] {p : ℕ} (hp : p.Prime) (hp1 : v (p : M) < 1)
    (hD : ∀ (σ : M ≃ₐ[K] M) (x : M), v (σ x) = v x)
    (hI : ∀ (σ : M ≃ₐ[K] M) (x : M), v x ≤ 1 → v (σ x - x) < 1) : Group.IsSolvable (M ≃ₐ[K] M) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Group.IsNilpotent (wildInertia v hD) := (isPGroup_wildInertia hp hp1 hD).isNilpotent
  refine Group.isSolvable_of_ker_le_range (wildInertia v hD).subtype (Abelianization.of (G := M ≃ₐ[K] M)) ?_
  rw [Subgroup.range_subtype]
  refine le_trans (le_of_eq ?_) (commutator_le_wildInertia hD hI)
  exact QuotientGroup.ker_mk' _

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.FieldTowers
