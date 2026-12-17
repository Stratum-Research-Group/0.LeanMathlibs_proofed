import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.BinomialValuationBounds.Basic
import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.GaloisDistance
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.RootCloseness
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications.ReductionSteps Desingularization.SemistableReduction.RegularModels.ChartExpansion.GaloisDescent

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

theorem pow_sub_pow_close {p : ℕ} (hp : p.Prime) {U c τ : Ω} {j : ℕ} {ρ R : ℝ≥0} (hR : w (U - c) ≤ R) (hρR : ρ ≤ R)
    (hτ : w (U - τ) < ρ) (hadm : w (p : Ω) * R ^ p ^ j < ρ ^ p ^ j) :
    w ((τ - c) ^ p ^ j - (U - c) ^ p ^ j) < ρ ^ p ^ j := by
  have hτ' : w (τ - U) < ρ := by rwa [Valuation.map_sub_swap]
  have h := valuation_add_pow_sub_le w hp (U - c) (τ - U) j hR (hτ'.le.trans hρR)
  have e : (τ - c) ^ p ^ j - (U - c) ^ p ^ j =
      ((U - c + (τ - U)) ^ p ^ j - ((U - c) ^ p ^ j + (τ - U) ^ p ^ j)) + (τ - U) ^ p ^ j := by
    have hs : U - c + (τ - U) = τ - c := by ring
    rw [hs]; ring
  rw [e]
  refine (w.map_add _ _).trans_lt (max_lt (h.trans_lt hadm) ?_)
  rw [map_pow]
  exact pow_lt_pow_left₀ hτ' zero_le (pow_pos hp.pos j).ne'

theorem exists_root_close {p : ℕ} (hp : p.Prime) {x y : Ω} {j : ℕ} {ρ R : ℝ≥0} (hx : w x ≤ R) (hy : w y ≤ R)
    (h : w (x ^ p ^ j - y ^ p ^ j) < ρ ^ p ^ j) (hadm : w (p : Ω) * R ^ p ^ j < ρ ^ p ^ j) : w (x - y) < ρ := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simpa using h
  have h1 := valuation_sub_pow_sub_le w hp x y hj hx hy
  have e : (x - y) ^ p ^ j = ((x - y) ^ p ^ j - (x ^ p ^ j - y ^ p ^ j)) + (x ^ p ^ j - y ^ p ^ j) := by ring
  have h2 : w ((x - y) ^ p ^ j) < ρ ^ p ^ j := by
    rw [e]; exact (w.map_add _ _).trans_lt (max_lt (h1.trans_lt hadm) h)
  rw [map_pow] at h2
  exact lt_of_pow_lt_pow_left₀ _ zero_le h2

end

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

theorem exists_center (l : IntermediateField k Ω) (U : Ω) (π ϑ ρ' : ℝ≥0) (q : ℕ) (hρ : 0 < LocalUniformization.dist w U l) (hπ : π < ϑ)
    (hρ' : ρ' < LocalUniformization.dist w U l) (hq : 0 < q) :
    ∃ c ∈ l, IsConvergent w U c ∧ (LocalUniformization.dist w U l = w U → c = 0) ∧ π * w (U - c) ^ q < ϑ * LocalUniformization.dist w U l ^ q ∧
      ρ' * w (U - c) ^ (q - 1) < LocalUniformization.dist w U l ^ q := by
  set ρ := LocalUniformization.dist w U l with hρdef
  have h1 : π * ρ ^ q < ϑ * ρ ^ q := mul_lt_mul_of_pos_right hπ (pow_pos hρ q)
  have h2 : ρ' * ρ ^ (q - 1) < ρ ^ q := by
    calc ρ' * ρ ^ (q - 1) < ρ * ρ ^ (q - 1) := mul_lt_mul_of_pos_right hρ' (pow_pos hρ _)
      _ = ρ ^ q := by rw [← pow_succ', Nat.sub_add_cancel hq]
  have hle : ρ ≤ w U := by
    have hd := dist_le w (T := U) l.zero_mem
    rwa [sub_zero] at hd
  rcases hle.eq_or_lt with heq | hlt
  · refine ⟨0, l.zero_mem, Or.inl rfl, fun _ => rfl, ?_, ?_⟩
    · rw [sub_zero, ← heq]; exact h1
    · rw [sub_zero, ← heq]; exact h2
  have hev : ∀ᶠ R in nhds ρ, π * R ^ q < ϑ * ρ ^ q ∧ ρ' * R ^ (q - 1) < ρ ^ q ∧ R < w U := by
    have t1 : Filter.Tendsto (fun R : ℝ≥0 => π * R ^ q) (nhds ρ) (nhds (π * ρ ^ q)) :=
      (continuous_const.mul (continuous_pow q)).tendsto ρ
    have t2 : Filter.Tendsto (fun R : ℝ≥0 => ρ' * R ^ (q - 1)) (nhds ρ) (nhds (ρ' * ρ ^ (q - 1))) :=
      (continuous_const.mul (continuous_pow (q - 1))).tendsto ρ
    exact (t1.eventually_lt tendsto_const_nhds h1).and
      ((t2.eventually_lt tendsto_const_nhds h2).and (eventually_lt_nhds hlt))
  obtain ⟨u, hu, hsub⟩ := exists_Ico_subset_of_mem_nhds hev ⟨ρ + 1, lt_add_one ρ⟩
  obtain ⟨c, hc, hcu⟩ := exists_lt_dist w (show LocalUniformization.dist w U l < u from hu)
  obtain ⟨g1, g2, g3⟩ := hsub ⟨dist_le w hc, hcu⟩
  refine ⟨c, hc, Or.inr ⟨?_, g3⟩, fun h => absurd h hlt.ne, g1, g2⟩
  have hc' : c = U - (U - c) := by ring
  rw [hc', Valuation.map_sub_eq_of_lt_left _ g3]

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.RootCloseness
