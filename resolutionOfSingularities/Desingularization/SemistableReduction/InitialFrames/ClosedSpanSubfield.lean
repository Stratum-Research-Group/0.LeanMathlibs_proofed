import Desingularization.SemistableReduction.InitialFrames.FrobeniusRootCoefficientNorms
open MvPowerSeries

universe u

namespace Desingularization.SemistableReduction.AffinoidFrames.FrobeniusSubstitution

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] (N : Subfield Q) {d : ℕ} (b : Fin d → Q)

def spanSet : Set Q := {x | ∃ c : Fin d → Q, (∀ i, c i ∈ N) ∧ x = ∑ i, c i * b i}

variable {N b}

lemma zero_mem_spanSet : (0 : Q) ∈ spanSet N b := ⟨0, fun _ => N.zero_mem, by simp⟩

lemma add_mem_spanSet {x y : Q} (hx : x ∈ spanSet N b) (hy : y ∈ spanSet N b) : x + y ∈ spanSet N b := by
  obtain ⟨c, hc, rfl⟩ := hx
  obtain ⟨c', hc', rfl⟩ := hy
  exact ⟨c + c', fun i => N.add_mem (hc i) (hc' i), by simp [add_mul, Finset.sum_add_distrib]⟩

lemma smul_mem_spanSet {a x : Q} (ha : a ∈ N) (hx : x ∈ spanSet N b) : a * x ∈ spanSet N b := by
  obtain ⟨c, hc, rfl⟩ := hx
  exact ⟨fun i => a * c i, fun i => N.mul_mem ha (hc i), by rw [Finset.mul_sum]; simp [mul_assoc]⟩

lemma neg_mem_spanSet {x : Q} (hx : x ∈ spanSet N b) : -x ∈ spanSet N b := by
  have := smul_mem_spanSet (N.neg_mem N.one_mem) hx
  simpa using this

lemma sum_mem_spanSet {ι : Type} (s : Finset ι) (f : ι → Q) (h : ∀ i ∈ s, f i ∈ spanSet N b) :
    ∑ i ∈ s, f i ∈ spanSet N b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_mem_spanSet
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact add_mem_spanSet (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma mul_mem_spanSet (hmul : ∀ i j, b i * b j ∈ spanSet N b) {x y : Q} (hx : x ∈ spanSet N b) (hy : y ∈ spanSet N b) :
    x * y ∈ spanSet N b := by
  obtain ⟨c, hc, rfl⟩ := hx
  obtain ⟨c', hc', rfl⟩ := hy
  rw [Finset.sum_mul]
  refine sum_mem_spanSet _ _ fun i _ => ?_
  rw [Finset.mul_sum]
  refine sum_mem_spanSet _ _ fun j _ => ?_
  have : c i * b i * (c' j * b j) = (c i * c' j) * (b i * b j) := by ring
  rw [this]
  exact smul_mem_spanSet (N.mul_mem (hc i) (hc' j)) (hmul i j)

lemma mem_spanSet_of_mem (h1 : (1 : Q) ∈ spanSet N b) {a : Q} (ha : a ∈ N) : a ∈ spanSet N b := by
  have := smul_mem_spanSet ha h1
  rwa [mul_one] at this

lemma pow_mem_spanSet (h1 : (1 : Q) ∈ spanSet N b) (hmul : ∀ i j, b i * b j ∈ spanSet N b) {x : Q} (hx : x ∈ spanSet N b)
    (m : ℕ) : x ^ m ∈ spanSet N b := by
  induction m with
  | zero => simpa using h1
  | succ m ih => rw [pow_succ]; exact mul_mem_spanSet hmul ih hx

def spanSubfield {p : ℕ} [Fact p.Prime] [CharP Q p] (e : ℕ) (h1 : (1 : Q) ∈ spanSet N b) (hmul : ∀ i j, b i * b j ∈ spanSet N b)
    (hq : ∀ i, b i ^ p ^ e ∈ N) : Subfield Q where
  carrier := spanSet N b
  mul_mem' := mul_mem_spanSet hmul
  one_mem' := h1
  add_mem' := add_mem_spanSet
  zero_mem' := zero_mem_spanSet
  neg_mem' := neg_mem_spanSet
  inv_mem' := by
    intro x hx
    by_cases hx0 : x = 0
    · rw [hx0, inv_zero]; exact zero_mem_spanSet
    have hq0 : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
    have hxq : x ^ p ^ e ∈ N := by
      obtain ⟨c, hc, rfl⟩ := hx
      rw [sum_pow_char_pow]
      exact N.sum_mem fun i _ => by rw [mul_pow]; exact N.mul_mem (N.pow_mem (hc i) _) (hq i)
    have e1 : x⁻¹ = x ^ (p ^ e - 1) * (x ^ p ^ e)⁻¹ := by
      have : x ^ p ^ e = x ^ (p ^ e - 1) * x := by
        rw [← pow_succ, Nat.sub_add_cancel hq0]
      rw [this, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hx0), one_mul]
    rw [e1]
    exact mul_mem_spanSet hmul (pow_mem_spanSet h1 hmul hx _) (mem_spanSet_of_mem h1 (N.inv_mem hxq))

theorem isClosed_spanSet [CompleteSpace Q] (hN : IsClosed (N : Set Q))
    (hort : ∀ c : Fin d → Q, (∀ i, c i ∈ N) → ∀ i, ‖c i‖ ≤ ‖∑ i', c i' * b i'‖) :
    IsClosed (spanSet N b) := by
  refine IsSeqClosed.isClosed fun {xs} {x} hxs hx => ?_
  choose c hc hxc using hxs
  have hcau : ∀ i, CauchySeq fun k => c k i := by
    intro i
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.1 hx.cauchySeq ε hε
    refine ⟨K, fun k hk l hl => ?_⟩
    have h := hort (fun i => c k i - c l i) (fun i => N.sub_mem (hc k i) (hc l i)) i
    have e : ∑ i', (c k i' - c l i') * b i' = xs k - xs l := by
      rw [hxc k, hxc l, ← Finset.sum_sub_distrib]
      simp [sub_mul]
    rw [e] at h
    rw [dist_eq_norm]
    exact h.trans_lt (by rw [← dist_eq_norm]; exact hK k hk l hl)
  choose cl hcl using fun i => cauchySeq_tendsto_of_complete (hcau i)
  refine ⟨cl, fun i => hN.mem_of_tendsto (hcl i) (Filter.Eventually.of_forall fun k => hc k i), ?_⟩
  have ht : Filter.Tendsto (fun k => ∑ i, c k i * b i) Filter.atTop (nhds (∑ i, cl i * b i)) :=
    tendsto_finsetSum _ fun i _ => (hcl i).mul_const _
  have : (fun k => ∑ i, c k i * b i) = xs := funext fun k => (hxc k).symm
  rw [this] at ht
  exact tendsto_nhds_unique hx ht

end

end Desingularization.SemistableReduction.AffinoidFrames.FrobeniusSubstitution
