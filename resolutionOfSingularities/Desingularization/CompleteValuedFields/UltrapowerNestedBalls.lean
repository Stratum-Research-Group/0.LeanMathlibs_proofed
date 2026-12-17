import Desingularization.CompleteValuedFields.NormedUltrapower
import Desingularization.CompleteValuedFields.MaximalImmediateExtension

open Filter Topology Polynomial
open scoped NNReal

universe u

namespace Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension

lemma norm_sub_le_of_consecutive_le {Ω : Type*} [NormedField Ω] [IsUltrametricDist Ω] (F : ℕ → Ω) (n : ℕ) {B : ℝ}
    (hB : 0 ≤ B) : ∀ m, n ≤ m → (∀ j, n ≤ j → j < m → ‖F (j + 1) - F j‖ ≤ B) →
      ‖F m - F n‖ ≤ B := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => intro _; simpa using hB
  | succ m hnm ih =>
    intro h
    have e : F (m + 1) - F n = (F (m + 1) - F m) + (F m - F n) := by ring
    rw [e]
    exact (norm_add_le_max _ _).trans (max_le (h m hnm (Nat.lt_succ_self m))
      (ih fun j h1 h2 => h j h1 (Nat.lt_succ_of_lt h2)))

section
variable {L : Type u} [Field L] (w : Valuation L ℝ≥0)

lemma apply_sub_le_of_consecutive_le (F : ℕ → L) (n : ℕ) {B : ℝ} (hB : 0 ≤ B) : ∀ m, n ≤ m →
    (∀ j, n ≤ j → j < m → (w (F (j + 1) - F j) : ℝ) ≤ B) → (w (F m - F n) : ℝ) ≤ B := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => intro _; simpa using hB
  | succ m hnm ih =>
    intro h
    have e : F (m + 1) - F n = (F (m + 1) - F m) + (F m - F n) := by ring
    rw [e]
    exact (apply_add_le_max w _ _).trans (max_le (h m hnm (Nat.lt_succ_self m))
      (ih fun j h1 h2 => h j h1 (Nat.lt_succ_of_lt h2)))

lemma coe_sub_apply (f g : boundedSequences w) (k : ℕ) :
    ((f - g : boundedSequences w) : ℕ → L) k = (f : ℕ → L) k - (g : ℕ → L) k := rfl

theorem nestedClosedBallsIntersect_normedUltrapower : NestedClosedBallsIntersect (NormedUltrapower w) := by
  classical
  intro c ρ hρ hc
  have hρ0 : ∀ n, 0 ≤ ρ n := fun n => (norm_nonneg _).trans (hc n)
  choose f hf using fun n => ultrapowerClass_surjective w (c n)
  let A : ℕ → Set ℕ := fun j =>
    {k | (w ((f (j + 1) : ℕ → L) k - (f j : ℕ → L) k) : ℝ) < ρ j + 1 / (j + 1)}
  have hA : ∀ j, ∀ᶠ k in hyperfilterNat, k ∈ A j := by
    intro j
    have h1 : ultralimNorm w (f (j + 1) - f j) ≤ ρ j := by
      rw [← norm_ultrapowerClass, ultrapowerClass_sub, hf, hf]; exact hc j
    have h2 : ultralimNorm w (f (j + 1) - f j) < ρ j + 1 / (j + 1) := by
      have : (0 : ℝ) < 1 / (j + 1) := by positivity
      linarith
    exact (tendsto_ultralimNorm w _).eventually (gt_mem_nhds h2)
  let N : ℕ → ℕ := fun k => Nat.findGreatest (fun n => ∀ j < n, k ∈ A j) k
  have hN : ∀ k j, j < N k → k ∈ A j := by
    intro k
    exact Nat.findGreatest_spec (P := fun n => ∀ j < n, k ∈ A j) (Nat.zero_le k)
      (fun j hj => absurd hj (Nat.not_lt_zero j))
  have hNge : ∀ k n, n ≤ k → (∀ j < n, k ∈ A j) → n ≤ N k :=
    fun k n h1 h2 => Nat.le_findGreatest h1 h2
  let x : ℕ → L := fun k => (f (N k) : ℕ → L) k
  have hx : ∀ n k, n ≤ N k → (w (x k - (f n : ℕ → L) k) : ℝ) ≤ ρ n + 1 / (n + 1) := by
    intro n k hn
    refine apply_sub_le_of_consecutive_le w (fun m => (f m : ℕ → L) k) n (by have := hρ0 n; positivity) (N k) hn ?_
    intro j hj1 hj2
    have h := hN k j hj2
    simp only [A, Set.mem_setOf_eq] at h
    refine h.le.trans (add_le_add (hρ hj1) ?_)
    gcongr
  obtain ⟨R0, hR0⟩ := (f 0).2
  have hxb : x ∈ boundedSequences w := by
    refine ⟨max (ρ 0 + 1) R0, fun k => ?_⟩
    have h1 := hx 0 k (Nat.zero_le _)
    have e : x k = (x k - (f 0 : ℕ → L) k) + (f 0 : ℕ → L) k := by ring
    rw [e]
    refine (apply_add_le_max w _ _).trans (max_le_max ?_ (hR0 k))
    simpa using h1
  refine ⟨ultrapowerClass w ⟨x, hxb⟩, fun n => ?_⟩
  have hm : ∀ m, ‖ultrapowerClass w ⟨x, hxb⟩ - c m‖ ≤ ρ m + 1 / (m + 1) := by
    intro m
    rw [← hf, ← ultrapowerClass_sub, norm_ultrapowerClass]
    apply ultralimNorm_le_of_eventually_le
    have hE : ∀ᶠ k in hyperfilterNat, m ≤ k ∧ ∀ j ∈ Finset.range m, k ∈ A j := by
      refine (Filter.eventually_ge_atTop m |>.filter_mono ?_).and
        ((Filter.eventually_all_finset _).2 fun j _ => hA j)
      exact (hyperfilter_le_cofinite).trans_eq Nat.cofinite_eq_atTop
    filter_upwards [hE] with k hk
    rw [coe_sub_apply]
    exact hx m k (hNge k m hk.1 fun j hj => hk.2 j (Finset.mem_range.2 hj))
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨m0, hm0⟩ := exists_nat_one_div_lt hε
  set m := max m0 n
  have hmn : n ≤ m := le_max_right _ _
  have h1 := hm m
  have h2 : ‖c m - c n‖ ≤ ρ n :=
    norm_sub_le_of_consecutive_le c n (hρ0 n) m hmn fun j hj _ => (hc j).trans (hρ hj)
  have h3 : 1 / ((m : ℝ) + 1) ≤ 1 / ((m0 : ℝ) + 1) := by
    gcongr; exact_mod_cast le_max_left m0 n
  have e : ultrapowerClass w ⟨x, hxb⟩ - c n = (ultrapowerClass w ⟨x, hxb⟩ - c m) + (c m - c n) := by ring
  rw [e]
  refine lt_of_le_of_lt ((norm_add_le_max _ _).trans (max_le_max h1 h2)) ?_
  rw [max_lt_iff]
  constructor
  · have := hρ hmn; linarith
  · linarith

end

end Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension
