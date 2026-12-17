import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ValuativePointCenter
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

namespace StableNormLeAlongMove

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem toFun_pow (w : SeminormPoint k K) {x : K} (hx : x ∈ w.R) (n : ℕ) : w.v (x ^ n) = w.v x ^ n := by
  induction n with
  | zero => simp [w.one]
  | succ n ih => rw [pow_succ, w.mul _ (pow_mem hx n) _ hx, ih, pow_succ]

theorem toFun_neg (w : SeminormPoint k K) {x : K} (hx : x ∈ w.R) : w.v (-x) = w.v x := by
  have h1 : w.v (-1 : K) = 1 := by
    have hm := w.mul (-1 : K) (neg_mem w.R.one_mem) (-1 : K) (neg_mem w.R.one_mem)
    rw [neg_one_mul, neg_neg, w.one] at hm
    have h0 := w.nonneg (-1 : K)
    nlinarith
  rw [neg_eq_neg_one_mul, w.mul _ (neg_mem w.R.one_mem) _ hx, h1, one_mul]

theorem sum_mem_support_and_toFun_lt (w : SeminormPoint k K) {ι : Type} (s : Finset ι) (x : ι → K) {M : ℝ} (hM : 0 < M)
    (h : ∀ i ∈ s, x i ∈ w.R ∧ w.v (x i) < M) : (∑ i ∈ s, x i) ∈ w.R ∧ w.v (∑ i ∈ s, x i) < M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨w.R.zero_mem, by rw [Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ValuativePointProperties.toFun_zero]; exact hM⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact ⟨w.R.add_mem h1.1 h2.1, lt_of_le_of_lt (w.add _ h1.1 _ h2.1) (max_lt h1.2 h2.2)⟩

theorem sum_mem_support_and_toFun_le (w : SeminormPoint k K) {ι : Type} (s : Finset ι) (x : ι → K) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i ∈ s, x i ∈ w.R ∧ w.v (x i) ≤ M) : (∑ i ∈ s, x i) ∈ w.R ∧ w.v (∑ i ∈ s, x i) ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨w.R.zero_mem, by rw [Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ValuativePointProperties.toFun_zero]; exact hM⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact ⟨w.R.add_mem h1.1 h2.1, (w.add _ h1.1 _ h2.1).trans (max_le h1.2 h2.2)⟩

variable {w : SeminormPoint k K} {R : Subalgebra k K}

theorem mem_support_and_toFun_le_of_mem_span (hc : w.HasCenterOn R) {I : Set K} (hI : I ⊆ R) {B : ℝ} (hB : 0 ≤ B) (hv : ∀ f ∈ I, w.v f ≤ B)
    {x : K} (hx : x ∈ Submodule.span R I) : x ∈ R ∧ w.v x ≤ B := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact ⟨hI hy, hv y hy⟩
  | zero => exact ⟨R.zero_mem, by rw [Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ValuativePointProperties.toFun_zero]; exact hB⟩
  | add a b _ _ ha hb => exact ⟨R.add_mem ha.1 hb.1, (w.add _ (hc.1 ha.1) _ (hc.1 hb.1)).trans (max_le ha.2 hb.2)⟩
  | smul r a _ ha =>
    have e : r • a = (r : K) * a := Subalgebra.smul_def r a
    rw [e]
    refine ⟨R.mul_mem r.2 ha.1, ?_⟩
    rw [w.mul _ (hc.1 r.2) _ (hc.1 ha.1)]
    have h1 := (hc.2 _ r.2).1
    nlinarith [w.nonneg (r : K), w.nonneg a]

theorem mem_support_and_toFun_le_pow_of_mem_span_pow (hc : w.HasCenterOn R) {I : Set K} (hI : I ⊆ R) {B : ℝ} (hB : 0 ≤ B) (hv : ∀ f ∈ I, w.v f ≤ B) :
    ∀ (j : ℕ) {x : K}, x ∈ ((Submodule.span R I) ^ j : Submodule R K) → x ∈ R ∧ w.v x ≤ B ^ j := by
  intro j
  induction j with
  | zero =>
    intro x hx
    rw [pow_zero, Submodule.mem_one] at hx
    obtain ⟨r, rfl⟩ := hx
    refine ⟨r.2, ?_⟩
    rw [pow_zero]
    exact (hc.2 _ r.2).1
  | succ j ih =>
    intro x hx
    rw [pow_succ'] at hx
    refine Submodule.mul_induction_on (C := fun x => x ∈ R ∧ w.v x ≤ B ^ (j + 1)) hx ?_ ?_
    · intro m hm y hy
      have h1 := mem_support_and_toFun_le_of_mem_span hc hI hB hv hm
      have h2 := ih hy
      refine ⟨R.mul_mem h1.1 h2.1, ?_⟩
      rw [w.mul _ (hc.1 h1.1) _ (hc.1 h2.1), pow_succ']
      exact mul_le_mul h1.2 h2.2 (w.nonneg _) hB
    · intro a b ha hb
      exact ⟨R.add_mem ha.1 hb.1, (w.add _ (hc.1 ha.1) _ (hc.1 hb.1)).trans (max_le ha.2 hb.2)⟩

theorem toFun_le_of_mem_integralClosure (hc : w.HasCenterOn R) {I : Set K} (hI : I ⊆ R) {B : ℝ} (hB : 0 ≤ B) (hv : ∀ f ∈ I, w.v f ≤ B)
    {h : K} (hR : h ∈ R) (hh : h ∈ integralClosureIdeal R I) : w.v h ≤ B := by
  obtain ⟨n, c, hn, hcm, heq⟩ := hh
  by_contra hlt
  push Not at hlt
  set t := w.v h with ht
  have ht0 : 0 < t := lt_of_le_of_lt hB hlt
  have hhw : h ∈ w.R := hc.1 hR
  have hS := sum_mem_support_and_toFun_lt w (Finset.range n) (fun i => c (n - i) * h ^ i) (pow_pos ht0 n) (fun i hi => by
    have hi' := Finset.mem_range.1 hi
    have hcb := mem_support_and_toFun_le_pow_of_mem_span_pow hc hI hB hv (n - i) (hcm (n - i))
    refine ⟨w.R.mul_mem (hc.1 hcb.1) (pow_mem hhw i), ?_⟩
    rw [w.mul _ (hc.1 hcb.1) _ (pow_mem hhw i), toFun_pow w hhw]
    have hk : 1 ≤ n - i := by omega
    have e : n = (n - i) + i := by omega
    calc w.v (c (n - i)) * t ^ i ≤ B ^ (n - i) * t ^ i :=
          mul_le_mul_of_nonneg_right hcb.2 (pow_nonneg ht0.le i)
      _ < t ^ (n - i) * t ^ i :=
          mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hlt hB (by omega)) (pow_pos ht0 i)
      _ = t ^ n := by rw [← pow_add, ← e])
  have e2 : h ^ n = -(∑ i ∈ Finset.range n, c (n - i) * h ^ i) := eq_neg_of_add_eq_zero_left heq
  have := congrArg w.v e2
  rw [toFun_pow w hhw, toFun_neg w hS.1] at this
  exact lt_irrefl _ (this ▸ hS.2)

end StableNormLeAlongMove

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
