import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CotangentHomologyValuationRing.Torsion
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.GoodReduction
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.FormalSmoothness

theorem mem_integers_of_isRoot_monic {p : ℕ} {L : Type u} [Field L] (v : Valuation L ℝ≥0) (hp : v (p : L) < 1) :
    projectiveLine v.integer (p : v.integer) := by
  intro a ha
  have ha' : 0 < v (a : L) := by
    rw [pos_iff_ne_zero, Valuation.ne_zero_iff]
    exact fun h => ha (Subtype.ext h)
  obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one ha' hp
  refine ⟨N, (Valuation.integer.integers v).dvd_of_le ?_⟩
  change v (((p : v.integer) ^ N : v.integer) : L) ≤ v (a : L)
  simpa using hN.le

theorem mem_integers_of_isRoot {p : ℕ} (hp : 0 < p) {C : Type u} [Field C] [IsAlgClosed C] (vC : Valuation C ℝ≥0) (c : vC.integer) :
    ∃ b : vC.integer, b ^ p = c := by
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (c : C) hp
  have hb1 : vC b ≤ 1 := by
    have h : vC b ^ p ≤ 1 := by
      rw [← map_pow, hb]
      exact c.2
    exact (pow_le_one_iff_of_nonneg zero_le hp.ne').1 h
  exact ⟨⟨b, hb1⟩, Subtype.ext hb⟩

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.GoodReduction
