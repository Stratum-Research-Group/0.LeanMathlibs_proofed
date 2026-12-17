import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussNorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GaussNormMultiplicativity
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

section
variable {R : Subalgebra vk.integer K} {ν : K → ℝ}

lemma map_neg_one (h : IsBoundedMulSeminorm R ν) : ν (-1) = 1 := by
  have hm := h.mul (-1) (R.neg_mem R.one_mem) (-1) (R.neg_mem R.one_mem)
  rw [neg_one_mul, neg_neg, h.one] at hm
  have h0 := h.nonneg (-1)
  have h2 : (ν (-1) - 1) * (ν (-1) + 1) = 0 := by ring_nf; linarith
  rcases mul_eq_zero.1 h2 with h3 | h3 <;> linarith

lemma map_neg (h : IsBoundedMulSeminorm R ν) {x : K} (hx : x ∈ R) : ν (-x) = ν x := by
  have hm := h.mul (-1) (R.neg_mem R.one_mem) x hx
  rw [neg_one_mul] at hm
  rw [hm, map_neg_one h, one_mul]

lemma map_pow (h : IsBoundedMulSeminorm R ν) {x : K} (hx : x ∈ R) (n : ℕ) : ν (x ^ n) = ν x ^ n := by
  induction n with
  | zero => simp [h.one]
  | succ n ih => rw [pow_succ, h.mul _ (R.pow_mem hx n) _ hx, ih, pow_succ]

lemma map_add_eq_of_lt (h : IsBoundedMulSeminorm R ν) {x y : K} (hx : x ∈ R) (hy : y ∈ R) (hlt : ν y < ν x) : ν (x + y) = ν x := by
  apply le_antisymm
  · exact (h.add x hx y hy).trans (max_le le_rfl hlt.le)
  · have h1 := h.add (x + y) (R.add_mem hx hy) (-y) (R.neg_mem hy)
    rw [add_neg_cancel_right, map_neg h hy] at h1
    rcases le_max_iff.1 h1 with h2 | h2
    · exact h2
    · exact absurd h2 (not_le.2 hlt)

lemma sum_mem_and_map_sum_le (h : IsBoundedMulSeminorm R ν) {ι : Type*} (s : Finset ι) (f : ι → K) {t : ℝ} (ht : 0 ≤ t)
    (hR : ∀ i ∈ s, f i ∈ R) (hb : ∀ i ∈ s, ν (f i) ≤ t) : (∑ i ∈ s, f i) ∈ R ∧ ν (∑ i ∈ s, f i) ≤ t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.zero, ht]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    obtain ⟨h1, h2⟩ := ih (fun i hi => hR i (Finset.mem_insert_of_mem hi))
      (fun i hi => hb i (Finset.mem_insert_of_mem hi))
    have ha' := hR a (Finset.mem_insert_self a s)
    exact ⟨R.add_mem ha' h1, (h.add _ ha' _ h1).trans (max_le (hb a (Finset.mem_insert_self a s)) h2)⟩

lemma map_sum_lt (h : IsBoundedMulSeminorm R ν) {ι : Type*} (s : Finset ι) (f : ι → K) {t : ℝ} (ht : 0 < t)
    (hR : ∀ i ∈ s, f i ∈ R) (hb : ∀ i ∈ s, ν (f i) < t) : ν (∑ i ∈ s, f i) < t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.zero, ht]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h2 := ih (fun i hi => hR i (Finset.mem_insert_of_mem hi))
      (fun i hi => hb i (Finset.mem_insert_of_mem hi))
    have h1 := (sum_mem_and_map_sum_le h s f ht.le (fun i hi => hR i (Finset.mem_insert_of_mem hi))
      (fun i hi => (hb i (Finset.mem_insert_of_mem hi)).le)).1
    have ha' := hR a (Finset.mem_insert_self a s)
    exact lt_of_le_of_lt (h.add _ ha' _ h1) (max_lt (hb a (Finset.mem_insert_self a s)) h2)

lemma mem_and_le_of_mem_span (h : IsBoundedMulSeminorm R ν) {S : Set K} {t : ℝ} (hS : S ⊆ R) (ht : 0 ≤ t) (hb : ∀ s ∈ S, ν s ≤ t) :
    ∀ f ∈ span R S, f ∈ R ∧ ν f ≤ t := by
  intro f hf
  change f ∈ Submodule.span R S at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact ⟨hS hx, hb x hx⟩
  | zero => exact ⟨R.zero_mem, by rw [h.zero]; exact ht⟩
  | add x y _ _ hx hy => exact ⟨R.add_mem hx.1 hy.1, (h.add _ hx.1 _ hy.1).trans (max_le hx.2 hy.2)⟩
  | smul a x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul]
    refine ⟨R.mul_mem a.2 hx.1, ?_⟩
    rw [h.mul _ a.2 _ hx.1]
    calc ν a * ν x ≤ 1 * t := mul_le_mul (h.le_one _ a.2) hx.2 (h.nonneg _) zero_le_one
      _ = t := one_mul t

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GaussNormMultiplicativity
