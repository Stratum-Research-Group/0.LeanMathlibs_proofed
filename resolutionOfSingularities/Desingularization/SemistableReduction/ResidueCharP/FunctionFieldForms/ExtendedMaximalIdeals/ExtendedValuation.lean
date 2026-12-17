import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.ValuationPowerDescent
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

def PowValuationEqIncl (L : FunctionFieldForm g K) (B : ValuationSubring K) (x : K) (t : ℕ) (y : L.FormField) : Prop :=
  0 < t ∧ y ≠ 0 ∧ B.valuation x ^ t = B.valuation (L.incl y)

open Classical in
noncomputable def extendedValuationFun (L : FunctionFieldForm g K) (v' : Valuation L.FormField ℝ≥0) (B : ValuationSubring K) (x : K) : ℝ≥0 :=
  if h : ∃ p : ℕ × L.FormField, PowValuationEqIncl L B x p.1 p.2 then v' h.choose.2 ^ ((h.choose.1 : ℝ)⁻¹) else 0

variable (L : FunctionFieldForm g K) (v' : Valuation L.FormField ℝ≥0) (B : ValuationSubring K)

theorem ne_zero_of_powValuationEqIncl {x : K} {t : ℕ} {y : L.FormField} (h : PowValuationEqIncl L B x t y) : x ≠ 0 := by
  rintro rfl
  have e := h.2.2
  rw [map_zero, zero_pow h.1.ne'] at e
  exact h.2.1 ((map_eq_zero L.incl).mp ((Valuation.zero_iff _).mp e.symm))

theorem extendedValuationFun_zero : extendedValuationFun L v' B 0 = 0 := by
  unfold extendedValuationFun
  rw [dif_neg]
  rintro ⟨p, hp⟩
  exact ne_zero_of_powValuationEqIncl L B hp rfl

variable (hF : ∀ y z : L.FormField, z ≠ 0 → (B.valuation (L.incl y) ≤ B.valuation (L.incl z) ↔ v' y ≤ v' z))
include hF

theorem pow_eq_pow_of_powValuationEqIncl {x : K} {t s : ℕ} {y z : L.FormField} (h1 : PowValuationEqIncl L B x t y) (h2 : PowValuationEqIncl L B x s z) :
    v' y ^ s = v' z ^ t := by
  have e : B.valuation (L.incl (y ^ s)) = B.valuation (L.incl (z ^ t)) := by
    simp only [map_pow]
    rw [← h1.2.2, ← h2.2.2, ← pow_mul, ← pow_mul, mul_comm s t]
  rw [← map_pow, ← map_pow]
  exact le_antisymm ((hF _ _ (pow_ne_zero _ h2.2.1)).mp e.le) ((hF _ _ (pow_ne_zero _ h1.2.1)).mp e.ge)

theorem extendedValuationFun_pow_eq {x : K} {t : ℕ} {y : L.FormField} (h : PowValuationEqIncl L B x t y) : extendedValuationFun L v' B x ^ t = v' y := by
  have hex : ∃ p : ℕ × L.FormField, PowValuationEqIncl L B x p.1 p.2 := ⟨(t, y), h⟩
  unfold extendedValuationFun
  rw [dif_pos hex]
  have hp := hex.choose_spec
  have hq := pow_eq_pow_of_powValuationEqIncl L v' B hF hp h
  have hn : hex.choose.1 ≠ 0 := hp.1.ne'
  apply (pow_left_inj₀ zero_le zero_le hn).mp
  rw [← pow_mul, mul_comm t, pow_mul, NNReal.rpow_inv_natCast_pow _ hn, hq]

theorem extendedValuationFun_mono {p q : K} (hp : p ≠ 0) (hq : q ≠ 0) (h : B.valuation p ≤ B.valuation q) :
    extendedValuationFun L v' B p ≤ extendedValuationFun L v' B q := by
  obtain ⟨t, ht, a, ha, hpa⟩ := exists_pow_valuation_eq_inclusion L B.valuation p hp
  obtain ⟨s, hs, b, hb, hqb⟩ := exists_pow_valuation_eq_inclusion L B.valuation q hq
  have e : B.valuation (L.incl (a ^ s)) ≤ B.valuation (L.incl (b ^ t)) := by
    simp only [map_pow]
    rw [← hpa, ← hqb, ← pow_mul, ← pow_mul, mul_comm s t]
    exact pow_le_pow_left₀ zero_le h _
  have e2 := (hF _ _ (pow_ne_zero _ hb)).mp e
  simp only [map_pow] at e2
  rw [← extendedValuationFun_pow_eq L v' B hF ⟨ht, ha, hpa⟩, ← extendedValuationFun_pow_eq L v' B hF ⟨hs, hb, hqb⟩, ← pow_mul, ← pow_mul,
    mul_comm s t] at e2
  exact (pow_le_pow_iff_left₀ zero_le zero_le (Nat.mul_pos ht hs).ne').mp e2

noncomputable def extendedValuation : Valuation K ℝ≥0 where
  toFun := extendedValuationFun L v' B
  map_zero' := extendedValuationFun_zero L v' B
  map_one' := by
    have h : PowValuationEqIncl L B 1 1 1 := ⟨one_pos, one_ne_zero, by simp⟩
    simpa using extendedValuationFun_pow_eq L v' B hF h
  map_mul' x y := by
    by_cases hx : x = 0
    · subst hx; simp [extendedValuationFun_zero]
    by_cases hy : y = 0
    · subst hy; simp [extendedValuationFun_zero]
    obtain ⟨t, ht, a, ha, hxa⟩ := exists_pow_valuation_eq_inclusion L B.valuation x hx
    obtain ⟨s, hs, b, hb, hyb⟩ := exists_pow_valuation_eq_inclusion L B.valuation y hy
    have hr : PowValuationEqIncl L B (x * y) (t * s) (a ^ s * b ^ t) := by
      refine ⟨Nat.mul_pos ht hs, mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb), ?_⟩
      simp only [map_mul, map_pow]
      rw [mul_pow, ← hxa, ← hyb, ← pow_mul, ← pow_mul, mul_comm s t]
    have h1 := extendedValuationFun_pow_eq L v' B hF hr
    have h2 := extendedValuationFun_pow_eq L v' B hF ⟨ht, ha, hxa⟩
    have h3 := extendedValuationFun_pow_eq L v' B hF ⟨hs, hb, hyb⟩
    apply (pow_left_inj₀ zero_le zero_le (Nat.mul_pos ht hs).ne').mp
    show extendedValuationFun L v' B (x * y) ^ (t * s) = (extendedValuationFun L v' B x * extendedValuationFun L v' B y) ^ (t * s)
    rw [h1, mul_pow, pow_mul, h2, mul_comm t s, pow_mul, h3, map_mul, map_pow, map_pow]
  map_add_le_max' x y := by
    show extendedValuationFun L v' B (x + y) ≤ max (extendedValuationFun L v' B x) (extendedValuationFun L v' B y)
    by_cases hxy : x + y = 0
    · rw [hxy, extendedValuationFun_zero]; exact zero_le
    by_cases hx : x = 0
    · subst hx; simp [extendedValuationFun_zero]
    by_cases hy : y = 0
    · subst hy; simp [extendedValuationFun_zero]
    rcases le_total (B.valuation x) (B.valuation y) with h | h
    · exact le_max_of_le_right (extendedValuationFun_mono L v' B hF hxy hy (le_trans (Valuation.map_add _ _ _) (max_le h le_rfl)))
    · exact le_max_of_le_left (extendedValuationFun_mono L v' B hF hxy hx (le_trans (Valuation.map_add _ _ _) (max_le le_rfl h)))

theorem extendedValuation_apply (x : K) : extendedValuation L v' B hF x = extendedValuationFun L v' B x := rfl
end

end Desingularization.SemistableReduction.LevelIdeals
