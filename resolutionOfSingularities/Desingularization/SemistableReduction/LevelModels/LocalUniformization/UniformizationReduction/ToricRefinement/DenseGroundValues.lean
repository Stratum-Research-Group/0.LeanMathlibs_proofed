import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniformizationReduction.ToricRefinement.ToricRefinementDefs
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.GroundToricRefinement

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem denseGroundValues_of_valuation_lt_one [IsAlgClosed k] {t : k} (ht0 : 0 < w (algebraMap k Ω t))
    (ht1 : w (algebraMap k Ω t) < 1) : DenseGroundValues k w := by
  intro a b ha hab hb1
  have hb : 0 < b := ha.trans hab
  have hc : a / b < 1 := (div_lt_one hb).2 hab
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one ht0 hc
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hn
    exact absurd (hn.trans ht1) (lt_irrefl 1)
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq t (Nat.pos_of_ne_zero hn0)
  have hρn : w (algebraMap k Ω s) ^ n = w (algebraMap k Ω t) := by
    rw [← map_pow, ← map_pow, hs]
  have hρ1 : w (algebraMap k Ω s) < 1 := by
    by_contra h
    rw [not_lt] at h
    have := one_le_pow₀ h (n := n)
    rw [hρn] at this
    exact absurd ht1 (not_lt.2 this)
  have hρc : a / b < w (algebraMap k Ω s) := by
    by_contra h
    rw [not_lt] at h
    have := pow_le_pow_left₀ zero_le h n
    rw [hρn] at this
    exact absurd hn (not_lt.2 this)
  have hρ0 : 0 < w (algebraMap k Ω s) := (div_pos ha hb).trans hρc
  classical
  have hex : ∃ m : ℕ, w (algebraMap k Ω s) ^ m < b := exists_pow_lt_of_lt_one hb hρ1
  have hm : w (algebraMap k Ω s) ^ Nat.find hex < b := Nat.find_spec hex
  have hm0 : Nat.find hex ≠ 0 := by
    intro h
    rw [h, pow_zero] at hm
    exact absurd (hm.trans_le hb1) (lt_irrefl 1)
  have hm1 : b ≤ w (algebraMap k Ω s) ^ (Nat.find hex - 1) :=
    not_lt.1 (Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hm0) one_pos))
  have hpow : w (algebraMap k Ω s) ^ Nat.find hex =
      w (algebraMap k Ω s) * w (algebraMap k Ω s) ^ (Nat.find hex - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)]
  have key : a < w (algebraMap k Ω s) ^ Nat.find hex := by
    calc a = a / b * b := (div_mul_cancel₀ a hb.ne').symm
      _ < w (algebraMap k Ω s) * b := mul_lt_mul_of_pos_right hρc hb
      _ ≤ w (algebraMap k Ω s) * w (algebraMap k Ω s) ^ (Nat.find hex - 1) :=
        mul_le_mul_of_nonneg_left hm1 zero_le
      _ = _ := hpow.symm
  refine ⟨s ^ Nat.find hex, pow_ne_zero _ ?_, ?_, ?_⟩
  · rintro rfl
    simp at hρ0
  · rw [map_pow, map_pow]
    exact key
  · rw [map_pow, map_pow]
    exact hm

theorem exists_lt_one_lt_pow {c : ℝ≥0} (hc : c < 1) (M : ℕ) : ∃ t : ℝ≥0, t < 1 ∧ c < t ^ M := by
  obtain ⟨c', hcc', hc'1⟩ := exists_between hc
  have hlt : c' ^ (((M + 1 : ℕ) : ℝ)⁻¹) < 1 := NNReal.rpow_lt_one hc'1 (by positivity)
  refine ⟨_, hlt, ?_⟩
  have h1 : (c' ^ (((M + 1 : ℕ) : ℝ)⁻¹)) ^ (M + 1) = c' :=
    NNReal.rpow_inv_natCast_pow c' (Nat.succ_ne_zero M)
  calc c < c' := hcc'
    _ = _ := h1.symm
    _ ≤ _ := pow_le_pow_of_le_one zero_le hlt.le (Nat.le_succ M)

theorem exists_lt_one_forall_mem_finset {α : Type u} {Q : α → ℝ≥0 → Prop} (Ψ : Finset α)
    (hQ : ∀ ψ ∈ Ψ, ∃ t : ℝ≥0, t < 1 ∧ ∀ s, t ≤ s → Q ψ s) (δ : ℝ≥0) (hδ : δ < 1) :
    ∃ t : ℝ≥0, δ ≤ t ∧ t < 1 ∧ ∀ s, t ≤ s → ∀ ψ ∈ Ψ, Q ψ s := by
  classical
  induction Ψ using Finset.induction_on with
  | empty => exact ⟨δ, le_rfl, hδ, fun _ _ ψ h => by simp at h⟩
  | @insert a Ψ _ ih =>
    obtain ⟨t1, h1, h1', h1Q⟩ := ih fun ψ hψ => hQ ψ (Finset.mem_insert_of_mem hψ)
    obtain ⟨t2, h2, h2Q⟩ := hQ a (Finset.mem_insert_self a Ψ)
    refine ⟨max t1 t2, le_max_of_le_left h1, max_lt h1' h2, fun s hs ψ hψ => ?_⟩
    rcases Finset.mem_insert.1 hψ with rfl | hψ
    · exact h2Q s ((le_max_right _ _).trans hs)
    · exact h1Q s ((le_max_left _ _).trans hs) ψ hψ

end Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.GroundToricRefinement
