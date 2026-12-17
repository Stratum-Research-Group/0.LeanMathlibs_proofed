import Desingularization.LogResolution.AbhyankarInequality.LocalMonomializationReductions
import Desingularization.LogResolution.AbhyankarInequality.HenselizationField
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.Henselization.ArtinSchreierApproximation
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

theorem charP_of_charP_baseField (p : ℕ) [CharP k p] : CharP Ω p :=
  charP_of_injective_algebraMap (algebraMap k Ω).injective p

theorem mem_of_pow_char_eq_self (p : ℕ) [Fact p.Prime] [CharP Ω p] (F : IntermediateField k Ω) {r : Ω}
    (hr : r ^ p = r) : r ∈ F := by
  have hbot : r ∈ (⊥ : Subfield Ω) := (Subfield.mem_bot_iff_pow_eq_self Ω p).2 hr
  have hle : (⊥ : Subfield Ω) ≤ F.toSubfield := bot_le
  exact hle hbot

theorem eval_map_mem_of_le {C L : IntermediateField k Ω} (hCL : C ≤ L) {T : Ω} (hT : T ∈ L)
    (q : Polynomial C) : (q.map (algebraMap C Ω)).eval T ∈ L := by
  rw [eval_map, eval₂_eq_sum_range]
  exact L.sum_mem fun i _ => L.mul_mem (hCL (q.coeff i).2) (pow_mem hT i)

theorem exists_map_eq_of_coeff_mem {C : IntermediateField k Ω} (G : Polynomial Ω) (hG : ∀ i, G.coeff i ∈ C) :
    ∃ P : Polynomial C, P.map (algebraMap C Ω) = G := by
  have hl : G ∈ lifts (algebraMap C Ω) :=
    (lifts_iff_coeff_lifts G).2 fun n => ⟨⟨G.coeff n, hG n⟩, rfl⟩
  exact (mem_lifts G).1 hl

variable (w : Valuation Ω ℝ≥0)

theorem valuation_sum_eq_of_forall_ne_lt {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → Ω) {m : ι} (hm : m ∈ S)
    (h : ∀ i ∈ S, i ≠ m → w (f i) < w (f m)) : w (∑ i ∈ S, f i) = w (f m) := by
  rw [← Finset.add_sum_erase S f hm]
  by_cases h0 : w (f m) = 0
  · have hz : ∑ i ∈ S.erase m, f i = 0 := Finset.sum_eq_zero fun i hi => by
      have hlt := h i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
      rw [h0] at hlt
      exact absurd hlt not_lt_zero
    rw [hz, add_zero]
  · refine w.map_add_eq_of_lt_left ?_
    exact w.map_sum_lt' (pos_iff_ne_zero.2 h0) fun i hi =>
      h i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)

theorem valuation_sum_le_of_forall_le {ι : Type*} (S : Finset ι) (f : ι → Ω) {g : ℝ≥0} (h : ∀ i ∈ S, w (f i) ≤ g) :
    w (∑ i ∈ S, f i) ≤ g :=
  w.map_sum_le h

theorem exists_gt_forall_mul_pow_lt (ρ K : ℝ≥0) (S : Finset ℕ) (a : ℕ → ℝ≥0) (h : ∀ i ∈ S, a i * ρ ^ i < K) :
    ∃ s₁, ρ < s₁ ∧ ∀ s, ρ ≤ s → s < s₁ → ∀ i ∈ S, a i * s ^ i < K := by
  have hev : ∀ᶠ s in nhds ρ, ∀ i ∈ S, a i * s ^ i < K := by
    rw [Filter.eventually_all_finset]
    intro i hi
    have hc : Continuous fun s : ℝ≥0 => a i * s ^ i := by fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (h i hi))
  obtain ⟨u, hu, hsub⟩ := exists_Ico_subset_of_mem_nhds hev ⟨ρ + 1, by simp⟩
  exact ⟨u, hu, fun s h1 h2 => hsub ⟨h1, h2⟩⟩

end Desingularization.LogResolution.Henselization.ArtinSchreierApproximation
