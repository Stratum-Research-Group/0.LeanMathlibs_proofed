import Desingularization.SemistableReduction.SameTranscendenceDegree.ValueOutsideGroupPrinciples
import Desingularization.SemistableReduction.ChartsOfValuations.MonomialDomination
import Desingularization.SemistableReduction.SameTranscendenceDegree.PotentialProgress
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.GoodCharts.UnitAndCoordinateAdjunction
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem isMin_and_infDist_eq_of_valuation_ne {l : IntermediateField k Ω} {U c0 : Ω} (hc0l : c0 ∈ l)
    (hc0 : ∀ b ∈ l, w b ≠ w (U - c0)) :
    (∀ c ∈ l, w (U - c0) ≤ w (U - c)) ∧ infDist w U l = w (U - c0) := by
  have key : ∀ c ∈ l, w (U - c0) ≤ w (U - c) := by
    intro c hc
    by_contra hlt
    rw [not_le] at hlt
    apply hc0 (c - c0) (sub_mem hc hc0l)
    have hcc : c - c0 = (U - c0) - (U - c) := by ring
    rw [hcc, Valuation.map_sub_eq_of_lt_left _ hlt]
  refine ⟨key, le_antisymm ?_ ?_⟩
  · exact ciInf_le (OrderBot.bddBelow _) (⟨c0, hc0l⟩ : l)
  · exact le_ciInf fun c => key c c.2

theorem valuation_lt_one_of_isAdmissibleState {l : IntermediateField k Ω} {U c0 : Ω} (hc0l : c0 ∈ l)
    (hc0 : ∀ b ∈ l, w b ≠ w (U - c0)) (hSt : IsAdmissibleState w l U) : w U < 1 := by
  rcases hSt.2.2.2 with h | ⟨h1, h2⟩
  · exact h
  · exfalso
    have hle := (isMin_and_infDist_eq_of_valuation_ne hc0l hc0).1 0 (zero_mem _)
    rw [sub_zero, h1] at hle
    have hge := h2 c0 hc0l
    exact hc0 1 (one_mem _) (by rw [map_one]; exact le_antisymm hge hle)

theorem exists_center_of_valuation_ne {l : IntermediateField k Ω} {U c0 : Ω} (hc0l : c0 ∈ l)
    (hc0 : ∀ b ∈ l, w b ≠ w (U - c0)) :
    ∃ c ∈ l, w (U - c) = w (U - c0) ∧ (c = 0 ∨ (w c = w U ∧ w (U - c) < w U)) := by
  have hle := (isMin_and_infDist_eq_of_valuation_ne hc0l hc0).1 0 (zero_mem _)
  rw [sub_zero] at hle
  rcases hle.lt_or_eq with hlt | heq
  · refine ⟨c0, hc0l, rfl, Or.inr ⟨?_, hlt⟩⟩
    have hc : c0 = U - (U - c0) := by ring
    rw [hc, Valuation.map_sub_eq_of_lt_left _ hlt]
  · exact ⟨0, zero_mem _, by rw [sub_zero, heq], Or.inl rfl⟩

theorem pow_prime_pow_sub_eq_sub_pow_sub {p : ℕ} [Fact p.Prime] [CharP Ω p] (U c a : Ω) (j : ℕ) :
    U ^ p ^ j - a = (U - c) ^ p ^ j - (a - c ^ p ^ j) := by
  have h : (U - c + c) ^ p ^ j = (U - c) ^ p ^ j + c ^ p ^ j := add_pow_char_pow ..
  rw [sub_add_cancel] at h
  rw [h]
  ring

end Desingularization.SemistableReduction.GoodCharts.UnitAndCoordinateAdjunction
