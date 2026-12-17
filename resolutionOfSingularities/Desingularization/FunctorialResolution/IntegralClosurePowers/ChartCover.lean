import Desingularization.FunctorialResolution.IntegralClosurePowers.ChartSubring
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory
open scoped Pointwise

universe u

namespace Desingularization.FunctorialResolution.IntegralClosurePowers

theorem chart_cover_of_integralClosure_pow {R S : Type u} [CommRing R] [CommRing S] (ψ : R →+* S) (q : Ideal S) [hq : q.IsPrime]
    (G : Finset R) (d : ℕ) (hd : 0 < d) (J : Ideal R) (hKJ : Ideal.span (G : Set R) ^ d ≤ J)
    (hJ : ∀ x ∈ J, IsIntegralOverIdeal (Ideal.span (G : Set R) ^ d) x) (γ : S) (hγ : γ ∈ nonZeroDivisors S)
    (hJγ : ∀ x ∈ J, ∃ u, ψ x = γ * u) (c : R) (hc : c ∈ J) (hcγ : ψ c = γ) :
    ∃ a ∈ G, ∃ u ∉ q, ψ (a ^ d) = γ * u := by
  classical
  by_contra hne
  push Not at hne
  choose! w hw using hJγ
  have haJ : ∀ a ∈ (G : Set R), a ^ d ∈ J := fun a ha =>
    hKJ (Ideal.pow_mem_pow (Ideal.subset_span ha) d)
  have hG : ∀ a ∈ (G : Set R), w (a ^ d) ∈ q := fun a ha => by
    by_contra h
    exact hne a (Finset.mem_coe.mp ha) (w (a ^ d)) h (hw _ (haJ a ha))
  
  have hIK : Ideal.span (G : Set R) ^ d ≤ Ideal.comap ψ (Ideal.span {γ} * q) := by
    show Submodule.span R (G : Set R) ^ d ≤ _
    rw [Submodule.span_pow, Submodule.span_le]
    intro m hm
    have hmJ : m ∈ J := by
      apply hKJ
      show m ∈ Submodule.span R (G : Set R) ^ d
      rw [Submodule.span_pow]
      exact Submodule.subset_span hm
    obtain ⟨f, rfl⟩ := Set.mem_pow.mp hm
    rw [List.prod_ofFn] at hmJ ⊢
    rw [SetLike.mem_coe, Ideal.mem_comap, Ideal.mem_span_singleton_mul]
    refine ⟨w _, ?_, (hw _ hmJ).symm⟩
    apply hq.mem_of_pow_mem d
    have key : γ ^ d * w (∏ i, (f i : R)) ^ d = γ ^ d * ∏ i, w ((f i : R) ^ d) := by
      calc γ ^ d * w (∏ i, (f i : R)) ^ d = ψ (∏ i, (f i : R)) ^ d := by
            rw [hw _ hmJ, mul_pow]
        _ = ∏ i, ψ ((f i : R) ^ d) := by
            rw [← map_pow, ← Finset.prod_pow, map_prod]
        _ = ∏ i, (γ * w ((f i : R) ^ d)) :=
            Finset.prod_congr rfl (fun i _ => hw _ (haJ _ (f i).2))
        _ = γ ^ d * ∏ i, w ((f i : R) ^ d) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [(mul_cancel_left_mem_nonZeroDivisors (pow_mem hγ d)).mp key]
    exact Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ ⟨0, hd⟩)) (hG _ (f _).2)
  
  have hpow : ∀ k : ℕ, ∀ y ∈ (Ideal.span (G : Set R) ^ d) ^ (k + 1),
      ∃ t ∈ q, γ ^ (k + 1) * t = ψ y := by
    intro k y hy
    have h1 : ψ y ∈ Ideal.map ψ ((Ideal.span (G : Set R) ^ d) ^ (k + 1)) :=
      Ideal.mem_map_of_mem ψ hy
    rw [Ideal.map_pow] at h1
    have h2 := Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr hIK) (k + 1) h1
    rw [mul_pow, Ideal.span_singleton_pow] at h2
    exact Ideal.mem_span_singleton_mul.mp
      (Ideal.mul_mono_right (Ideal.pow_le_self (Nat.succ_ne_zero k)) h2)
  
  obtain ⟨n, cc, hcc, heq⟩ := hJ c hc
  have hcoef : ∀ i, i < n → ∃ t ∈ q, γ ^ (n - i) * t = ψ (cc (n - i)) := by
    intro i hi
    have h := hpow (n - i - 1) (cc (n - i)) (by rw [show n - i - 1 + 1 = n - i by omega]; exact hcc _)
    rwa [show n - i - 1 + 1 = n - i by omega] at h
  choose! t ht htq using hcoef
  have hS := congrArg ψ heq
  simp only [map_add, map_sum, map_mul, map_pow, map_zero, hcγ] at hS
  have hsum : ∑ i ∈ Finset.range n, ψ (cc (n - i)) * γ ^ i = γ ^ n * ∑ i ∈ Finset.range n, t i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi' := Finset.mem_range.mp hi
    rw [← htq i hi', mul_right_comm, ← pow_add, Nat.sub_add_cancel hi'.le]
  rw [hsum, ← mul_one_add (γ ^ n) _] at hS
  have h0 : (1 : S) + ∑ i ∈ Finset.range n, t i = 0 := by
    have := (mul_cancel_left_mem_nonZeroDivisors (pow_mem hγ n)).mp (hS.trans (mul_zero _).symm)
    exact this
  have hmem : (1 : S) ∈ q := by
    rw [eq_neg_of_add_eq_zero_left h0]
    exact q.neg_mem_iff.mpr (q.sum_mem (fun i hi => ht i (Finset.mem_range.mp hi)))
  exact hq.ne_top ((Ideal.eq_top_iff_one q).mpr hmem)

end Desingularization.FunctorialResolution.IntegralClosurePowers
