import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ValuationPowerOnFormField
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.LogBlowupOfToricResolution
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.FormEtaleAndValuationExtension
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ValuationSubringDominating
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

def PowValueEqLevel (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (B : ValuationSubring K) (x : K) (t : ℕ) (y : L.formField) : Prop :=
  0 < t ∧ y ≠ 0 ∧ B.valuation x ^ t = B.valuation (L.incl y)

open Classical in
noncomputable def extendedValuationFun (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (v' : Valuation L.formField ℝ≥0) (B : ValuationSubring K) (x : K) : ℝ≥0 :=
  if h : ∃ p : ℕ × L.formField, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.PowValueEqLevel L B x p.1 p.2 then v' h.choose.2 ^ ((h.choose.1 : ℝ)⁻¹) else 0

variable (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (v' : Valuation L.formField ℝ≥0) (B : ValuationSubring K)

theorem ne_zero_of_powValueEqLevel {x : K} {t : ℕ} {y : L.formField} (h : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.PowValueEqLevel L B x t y) : x ≠ 0 := by
  rintro rfl
  have e := h.2.2
  rw [map_zero, zero_pow h.1.ne'] at e
  exact h.2.1 ((map_eq_zero L.incl).mp ((Valuation.zero_iff _).mp e.symm))

theorem extendedValuationFun_zero : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.extendedValuationFun L v' B 0 = 0 := by
  unfold Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.extendedValuationFun
  rw [dif_neg]
  rintro ⟨p, hp⟩
  exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ne_zero_of_powValueEqLevel L B hp rfl

variable (hF : ∀ y z : L.formField, z ≠ 0 → (B.valuation (L.incl y) ≤ B.valuation (L.incl z) ↔ v' y ≤ v' z))
include hF

theorem valuation_pow_eq_pow_of_powValueEqLevel {x : K} {t s : ℕ} {y z : L.formField} (h1 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.PowValueEqLevel L B x t y) (h2 : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.PowValueEqLevel L B x s z) :
    v' y ^ s = v' z ^ t := by
  have e : B.valuation (L.incl (y ^ s)) = B.valuation (L.incl (z ^ t)) := by
    simp only [map_pow]
    rw [← h1.2.2, ← h2.2.2, ← pow_mul, ← pow_mul, mul_comm s t]
  rw [← map_pow, ← map_pow]
  exact le_antisymm ((hF _ _ (pow_ne_zero _ h2.2.1)).mp e.le) ((hF _ _ (pow_ne_zero _ h1.2.1)).mp e.ge)

theorem extendedValuationFun_pow_eq_of_powValueEqLevel {x : K} {t : ℕ} {y : L.formField} (h : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.PowValueEqLevel L B x t y) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.extendedValuationFun L v' B x ^ t = v' y := by
  have hex : ∃ p : ℕ × L.formField, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.PowValueEqLevel L B x p.1 p.2 := ⟨(t, y), h⟩
  unfold Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.extendedValuationFun
  rw [dif_pos hex]
  have hp := hex.choose_spec
  have hq := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.valuation_pow_eq_pow_of_powValueEqLevel L v' B hF hp h
  have hn : hex.choose.1 ≠ 0 := hp.1.ne'
  apply (pow_left_inj₀ zero_le zero_le hn).mp
  rw [← pow_mul, mul_comm t, pow_mul, NNReal.rpow_inv_natCast_pow _ hn, hq]

theorem extendedValuationFun_le_of_valuation_le {p q : K} (hp : p ≠ 0) (hq : q ≠ 0) (h : B.valuation p ≤ B.valuation q) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.extendedValuationFun L v' B p ≤ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.extendedValuationFun L v' B q := by
  obtain ⟨t, ht, a, ha, hpa⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_pow_valuation_eq_formField L B.valuation p hp
  obtain ⟨s, hs, b, hb, hqb⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_pow_valuation_eq_formField L B.valuation q hq
  have e : B.valuation (L.incl (a ^ s)) ≤ B.valuation (L.incl (b ^ t)) := by
    simp only [map_pow]
    rw [← hpa, ← hqb, ← pow_mul, ← pow_mul, mul_comm s t]
    exact pow_le_pow_left₀ zero_le h _
  have e2 := (hF _ _ (pow_ne_zero _ hb)).mp e
  simp only [map_pow] at e2
  rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.extendedValuationFun_pow_eq_of_powValueEqLevel L v' B hF ⟨ht, ha, hpa⟩, ← Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.extendedValuationFun_pow_eq_of_powValueEqLevel L v' B hF ⟨hs, hb, hqb⟩, ← pow_mul, ← pow_mul,
    mul_comm s t] at e2
  exact (pow_le_pow_iff_left₀ zero_le zero_le (Nat.mul_pos ht hs).ne').mp e2

noncomputable def extendedValuation : Valuation K ℝ≥0 where
  toFun := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.extendedValuationFun L v' B
  map_zero' := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.extendedValuationFun_zero L v' B
  map_one' := by
    have h : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.PowValueEqLevel L B 1 1 1 := ⟨one_pos, one_ne_zero, by simp⟩
    simpa using Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.extendedValuationFun_pow_eq_of_powValueEqLevel L v' B hF h
  map_mul' x y := by
    by_cases hx : x = 0
    · subst hx; simp [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.extendedValuationFun_zero]
    by_cases hy : y = 0
    · subst hy; simp [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.extendedValuationFun_zero]
    obtain ⟨t, ht, a, ha, hxa⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_pow_valuation_eq_formField L B.valuation x hx
    obtain ⟨s, hs, b, hb, hyb⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_pow_valuation_eq_formField L B.valuation y hy
    have hr : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.PowValueEqLevel L B (x * y) (t * s) (a ^ s * b ^ t) := by
      refine ⟨Nat.mul_pos ht hs, mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb), ?_⟩
      simp only [map_mul, map_pow]
      rw [mul_pow, ← hxa, ← hyb, ← pow_mul, ← pow_mul, mul_comm s t]
    have h1 := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.extendedValuationFun_pow_eq_of_powValueEqLevel L v' B hF hr
    have h2 := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.extendedValuationFun_pow_eq_of_powValueEqLevel L v' B hF ⟨ht, ha, hxa⟩
    have h3 := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.extendedValuationFun_pow_eq_of_powValueEqLevel L v' B hF ⟨hs, hb, hyb⟩
    apply (pow_left_inj₀ zero_le zero_le (Nat.mul_pos ht hs).ne').mp
    show Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.extendedValuationFun L v' B (x * y) ^ (t * s) = (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.extendedValuationFun L v' B x * Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.extendedValuationFun L v' B y) ^ (t * s)
    rw [h1, mul_pow, pow_mul, h2, mul_comm t s, pow_mul, h3, map_mul, map_pow, map_pow]
  map_add_le_max' x y := by
    show Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.extendedValuationFun L v' B (x + y) ≤ max (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.extendedValuationFun L v' B x) (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.extendedValuationFun L v' B y)
    by_cases hxy : x + y = 0
    · rw [hxy, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.extendedValuationFun_zero]; exact zero_le
    by_cases hx : x = 0
    · subst hx; simp [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.extendedValuationFun_zero]
    by_cases hy : y = 0
    · subst hy; simp [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.extendedValuationFun_zero]
    rcases le_total (B.valuation x) (B.valuation y) with h | h
    · exact le_max_of_le_right (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.extendedValuationFun_le_of_valuation_le L v' B hF hxy hy (le_trans (Valuation.map_add _ _ _) (max_le h le_rfl)))
    · exact le_max_of_le_left (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.extendedValuationFun_le_of_valuation_le L v' B hF hxy hx (le_trans (Valuation.map_add _ _ _) (max_le le_rfl h)))

theorem extendedValuation_apply (x : K) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.extendedValuation L v' B hF x = Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.extendedValuationFun L v' B x := rfl
end

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem valuation_algebraMap_le_valuation_algebraMap_iff (B : ValuationSubring K)
    (hW1 : ∀ c : g.Eb, g.vE c ≤ 1 → B.valuation (algebraMap g.Eb K c) ≤ 1)
    (hW2 : ∀ c : g.Eb, g.vE c < 1 → B.valuation (algebraMap g.Eb K c) < 1) (c d : g.Eb) (hd : d ≠ 0) :
    B.valuation (algebraMap g.Eb K c) ≤ B.valuation (algebraMap g.Eb K d) ↔ g.vE c ≤ g.vE d := by
  have hd' : 0 < B.valuation (algebraMap g.Eb K d) := (Valuation.pos_iff _).mpr ((map_ne_zero _).mpr hd)
  have hd'' : 0 < g.vE d := (Valuation.pos_iff _).mpr hd
  have e1 : B.valuation (algebraMap g.Eb K c) / B.valuation (algebraMap g.Eb K d) =
      B.valuation (algebraMap g.Eb K (c / d)) := by rw [map_div₀, map_div₀]
  have e2 : g.vE c / g.vE d = g.vE (c / d) := (map_div₀ _ _ _).symm
  rw [← div_le_one₀ hd', ← div_le_one₀ hd'', e1, e2]
  refine ⟨fun h => ?_, hW1 _⟩
  by_contra hlt
  rw [not_le] at hlt
  have hcd : g.vE ((c / d)⁻¹) < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hlt
  have h2 := hW2 _ hcd
  have hcd0 : c / d ≠ 0 := fun h0 => by rw [h0, map_zero] at hlt; exact absurd hlt (not_lt.mpr zero_le)
  rw [map_inv₀, map_inv₀] at h2
  have hpos : 0 < B.valuation (algebraMap g.Eb K (c / d)) := (Valuation.pos_iff _).mpr ((map_ne_zero _).mpr hcd0)
  exact absurd ((inv_lt_one₀ hpos).mp h2) (not_lt.mpr h)

theorem rankOneValuationExtends : _root_.Desingularization.SemistableReduction.LevelSubrings.RankOneValuationExtends.{u} := by
  intro kk _ g K _ _ L v' hv'
  have hkk : ∀ c : kk, v' (algebraMap kk L.formField c) ≤ 1 := fun c => by
    rw [hv' _ (algebraMap kk g.Eb c) (IntermediateField.algebraMap_mem _ c) (L.compat c)]
    exact g.valuation_algebraMap_le_one c
  let O' : Subalgebra kk L.formField := { v'.integer with algebraMap_mem' := hkk }
  have hmem : ∀ y, y ∈ O' ↔ v' y ≤ 1 := fun y => Iff.rfl
  have hval : ∀ x : L.formField, x ∈ O' ∨ x⁻¹ ∈ O' := fun x => by
    rcases le_total (v' x) 1 with h | h
    · exact Or.inl ((hmem x).mpr h)
    · right; rw [hmem, map_inv₀]; exact inv_le_one_of_one_le₀ h
  have hO : L.subfieldIntegers ⊆ (O' : Set L.formField) := by
    rintro y ⟨x, hx, hx1, hy⟩
    show y ∈ O'
    rw [hmem, hv' y x hx hy]; exact hx1
  have hpv : v' L.formUniformizer = g.vE L.ϖ := hv' _ _ L.mem L.embedding_formUniformizer_eq_uniformizer
  have hpi : L.formUniformizer ∈ Desingularization.LogRegularModels.nonUnits O' := by
    refine ⟨(hmem _).mpr (hpv ▸ L.lt.le), fun ⟨_, _, hi⟩ => ?_⟩
    have hi' := (hmem _).mp hi
    rw [map_inv₀, hpv] at hi'
    have hpos : 0 < g.vE L.ϖ := (Valuation.pos_iff _).mpr L.ne
    exact absurd (lt_of_lt_of_le L.lt ((inv_le_one₀ hpos).mp hi')) (lt_irrefl _)
  obtain ⟨B, hW1, hW2, hW3⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_valuationSubring_restricting_to L O' hval hO hpi
  have hF : ∀ y z : L.formField, z ≠ 0 → (B.valuation (L.incl y) ≤ B.valuation (L.incl z) ↔ v' y ≤ v' z) := by
    intro y z hz
    have hz' : 0 < B.valuation (L.incl z) := (Valuation.pos_iff _).mpr ((map_ne_zero _).mpr hz)
    have hz'' : 0 < v' z := (Valuation.pos_iff _).mpr hz
    have h := hW3 (y / z)
    rw [map_div₀, map_div₀, div_le_one₀ hz', hmem, map_div₀, div_le_one₀ hz''] at h
    exact h
  refine ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.extendedValuation L v' B hF, fun c => ?_, fun y => ?_⟩
  · rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.extendedValuation_apply]
    by_cases hc : c = 0
    · subst hc; rw [map_zero, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.extendedValuationFun_zero, map_zero]
    obtain ⟨t, ht, a, ha, hca⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_pow_valuation_eq_functionField g (B.valuation.comap (algebraMap g.Eb K)) c hc
    obtain ⟨y, hy⟩ := L.base (a : g.Eb) (L.le a.2)
    have hv'y := hv' y a (L.le a.2) hy
    have ha0 : (a : g.Eb) ≠ 0 := fun h => ha (Subtype.ext h)
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [map_zero] at hy
      exact ha0 ((map_eq_zero (algebraMap g.Eb K)).mp hy.symm)
    have hrep : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.PowValueEqLevel L B (algebraMap g.Eb K c) t y := ⟨ht, hy0, by rw [hy]; exact hca⟩
    have h1 := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.extendedValuationFun_pow_eq_of_powValueEqLevel L v' B hF hrep
    have h2 : g.vE c ^ t = g.vE a := by
      have e : B.valuation (algebraMap g.Eb K (c ^ t)) = B.valuation (algebraMap g.Eb K a) := by
        rw [map_pow, map_pow]; exact hca
      rw [← map_pow]
      exact le_antisymm ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.valuation_algebraMap_le_valuation_algebraMap_iff B hW1 hW2 _ _ ha0).mp e.le)
        ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.valuation_algebraMap_le_valuation_algebraMap_iff B hW1 hW2 _ _ (pow_ne_zero _ hc)).mp e.ge)
    apply (pow_left_inj₀ zero_le zero_le ht.ne').mp
    rw [h1, hv'y, h2]
  · rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.extendedValuation_apply]
    by_cases hy : y = 0
    · subst hy; rw [map_zero, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.extendedValuationFun_zero, map_zero]
    simpa using Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.extendedValuationFun_pow_eq_of_powValueEqLevel L v' B hF (⟨one_pos, hy, by rw [pow_one]⟩ : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.PowValueEqLevel L B (L.incl y) 1 y)
end

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
