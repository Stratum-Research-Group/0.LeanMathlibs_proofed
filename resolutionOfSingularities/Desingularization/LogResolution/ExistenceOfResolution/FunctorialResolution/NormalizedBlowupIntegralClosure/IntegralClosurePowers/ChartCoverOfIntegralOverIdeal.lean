import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.ChartSubring
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.IntegralOverIdeal
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.ChartCoverOfIntegralOverIdeal
open AlgebraicGeometry CategoryTheory
open scoped Pointwise

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.chart_cover_of_isIntegralOverIdeal {R S : Type u} [CommRing R] [CommRing S] (ψ : R →+* S) (q : Ideal S) [hq : q.IsPrime]
    (G : Finset R) (d : ℕ) (hd : 0 < d) (J : Ideal R) (hKJ : Ideal.span (G : Set R) ^ d ≤ J)
    (hJ : ∀ x ∈ J, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.IsIntegralOverIdeal (Ideal.span (G : Set R) ^ d) x) (γ : S) (hγ : γ ∈ nonZeroDivisors S)
    (hJγ : ∀ x ∈ J, ∃ u, ψ x = γ * u) (c : R) (hc : c ∈ J) (hcγ : ψ c = γ) :
    ∃ a ∈ G, ∃ u ∉ q, ψ (a ^ d) = γ * u := by
  classical
  by_contra hcon
  push_neg at hcon
  have hGq : ∀ a ∈ G, ∀ u, ψ (a ^ d) = γ * u → u ∈ q := fun a ha u hu ↦ by
    by_contra h
    exact hcon a ha u h hu
  have hGJ : ∀ a ∈ G, a ^ d ∈ J := fun a ha ↦
    hKJ (Ideal.pow_mem_pow (Ideal.subset_span (Finset.mem_coe.mpr ha)) d)
  have hmono : ∀ k, ∀ M ∈ (G : Set R) ^ k, ∃ w, ψ M ^ d = γ ^ k * w ∧ (0 < k → w ∈ q) := by
    intro k
    induction k with
    | zero =>
      intro M hM
      rw [pow_zero, Set.mem_one] at hM
      subst hM
      exact ⟨1, by simp, fun h ↦ absurd h (lt_irrefl 0)⟩
    | succ k ih =>
      intro M hM
      rw [pow_succ, Set.mem_mul] at hM
      obtain ⟨M', hM', a, ha, rfl⟩ := hM
      obtain ⟨w, hw, -⟩ := ih M' hM'
      obtain ⟨ua, hua⟩ := hJγ _ (hGJ a ha)
      refine ⟨w * ua, ?_, fun _ ↦ q.mul_mem_left w (hGq a ha ua hua)⟩
      rw [map_mul, mul_pow, hw, ← map_pow, hua, pow_succ]
      ring
  have hmonoq : ∀ M ∈ (G : Set R) ^ d, ∃ u ∈ q, ψ M = γ * u := by
    intro M hM
    have hMJ : M ∈ J := by
      apply hKJ
      show M ∈ Submodule.span R (G : Set R) ^ d
      rw [Submodule.span_pow]
      exact Submodule.subset_span hM
    obtain ⟨u, hu⟩ := hJγ M hMJ
    obtain ⟨w, hw, hwq⟩ := hmono d M hM
    refine ⟨u, ?_, hu⟩
    have h1 : u ^ d = w := by
      have h2 : γ ^ d * u ^ d = γ ^ d * w := by rw [← hw, hu, mul_pow]
      exact (mul_cancel_left_mem_nonZeroDivisors (pow_mem hγ d)).mp h2
    exact hq.mem_of_pow_mem d (h1 ▸ hwq hd)
  have hKq : Ideal.map ψ (Ideal.span (G : Set R) ^ d) ≤ Ideal.span {γ} * q := by
    rw [Ideal.map_le_iff_le_comap]
    show Submodule.span R (G : Set R) ^ d ≤ _
    rw [Submodule.span_pow, Submodule.span_le]
    intro M hM
    obtain ⟨u, hu, hMu⟩ := hmonoq M hM
    exact Ideal.mem_comap.mpr (Ideal.mem_span_singleton_mul.mpr ⟨u, hu, hMu.symm⟩)
  have hKqk : ∀ k, 0 < k → ∀ y ∈ (Ideal.span (G : Set R) ^ d) ^ k, ∃ t ∈ q, ψ y = γ ^ k * t := by
    intro k hk y hy
    have h1 : ψ y ∈ Ideal.map ψ ((Ideal.span (G : Set R) ^ d) ^ k) := Ideal.mem_map_of_mem _ hy
    rw [Ideal.map_pow] at h1
    have h2 := Ideal.pow_right_mono hKq k h1
    rw [mul_pow, Ideal.span_singleton_pow] at h2
    have h4 := Ideal.mul_mono_right (Ideal.pow_le_self (Nat.pos_iff_ne_zero.mp hk)) h2
    obtain ⟨t, ht, hte⟩ := Ideal.mem_span_singleton_mul.mp h4
    exact ⟨t, ht, hte.symm⟩
  obtain ⟨n, e, he, heq⟩ := hJ c hc
  have hψ := congrArg ψ heq
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.map_monic_equation, map_zero, hcγ] at hψ
  have ht : ∀ i ∈ Finset.range n, ∃ t ∈ q, ψ (e (n - i)) = γ ^ (n - i) * t := fun i hi ↦
    hKqk (n - i) (by have := Finset.mem_range.mp hi; omega) _ (he (n - i))
  choose! t htq hte using ht
  have h1 : γ ^ n * (1 + ∑ i ∈ Finset.range n, t i) = 0 := by
    rw [← hψ, mul_add, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hn : γ ^ n = γ ^ (n - i) * γ ^ i := by
      rw [← pow_add, Nat.sub_add_cancel (Finset.mem_range.mp hi).le]
    rw [hte i hi, hn]
    ring
  have h2 : 1 + ∑ i ∈ Finset.range n, t i = 0 :=
    (mul_left_mem_nonZeroDivisors_eq_zero_iff (pow_mem hγ n)).mp h1
  have h3 : (1 : S) ∈ q := by
    rw [eq_neg_of_add_eq_zero_left h2]
    exact q.neg_mem_iff.mpr (Ideal.sum_mem _ fun i hi ↦ htq i hi)
  exact hq.ne_top ((Ideal.eq_top_iff_one q).mpr h3)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.ChartCoverOfIntegralOverIdeal
