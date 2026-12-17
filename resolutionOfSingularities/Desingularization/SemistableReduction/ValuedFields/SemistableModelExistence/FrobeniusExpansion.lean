import Desingularization.SemistableReduction.ValuedFields.SemistableModelExistence.LeadingTerm
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ChartExpansion.LeadingTermCount

section
variable {S : Type*} [CommRing S] [Nontrivial S]

theorem exists_expansion (G : S[X]) (hG : G.Monic) :
    ∀ (n : ℕ) (ψ : S[X]), (ψ = 0 ∨ ψ.natDegree < G.natDegree * n) →
      ∃ Pi : ℕ → S[X], (∀ k, (Pi k).degree < G.degree) ∧
        ψ = ∑ k ∈ Finset.range n, Pi k * G ^ k := by
  intro n
  induction n with
  | zero =>
    intro ψ hψ
    have : ψ = 0 := by
      rcases hψ with h | h
      · exact h
      · simp at h
    subst this
    refine ⟨fun _ => 0, fun k => ?_, by simp⟩
    rw [degree_zero]; exact bot_lt_iff_ne_bot.2 (by
      rw [Ne, degree_eq_bot]; exact hG.ne_zero)
  | succ n ih =>
    intro ψ hψ
    have hQ : ψ /ₘ G = 0 ∨ (ψ /ₘ G).natDegree < G.natDegree * n := by
      by_cases h0 : ψ /ₘ G = 0
      · exact Or.inl h0
      · right
        have hψ0 : ψ ≠ 0 := by rintro rfl; exact h0 (zero_divByMonic G)
        rw [natDegree_divByMonic ψ hG]
        rcases hψ with h | h
        · exact absurd h hψ0
        · rw [Nat.mul_succ] at h
          have : G.natDegree ≤ ψ.natDegree := by
            by_contra hc
            apply h0
            rw [divByMonic_eq_zero_iff hG]
            rw [degree_eq_natDegree hψ0, degree_eq_natDegree hG.ne_zero]
            exact_mod_cast (not_le.1 hc)
          omega
    obtain ⟨Pi', hd, he⟩ := ih _ hQ
    refine ⟨fun k => if k = 0 then ψ %ₘ G else Pi' (k - 1), fun k => ?_, ?_⟩
    · by_cases hk : k = 0
      · simp only [hk, if_true]; exact degree_modByMonic_lt _ hG
      · simp only [hk, if_false]; exact hd _
    · rw [Finset.sum_range_succ']
      simp only [if_true, pow_zero, mul_one, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
      conv_lhs => rw [← modByMonic_add_div ψ G, he]
      rw [Finset.mul_sum, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      ring

end

section
variable {S : Type*} [CommRing S] (p : ℕ) [Fact p.Prime] [CharP S p]

theorem frobenius_expansion (j : ℕ) (a : S) (P : S[X]) :
    P ^ p ^ j = ∑ i ∈ Finset.range ((taylor a (P.map (iterateFrobenius S p j))).natDegree + 1),
      C ((taylor a (P.map (iterateFrobenius S p j))).coeff i) * (X ^ p ^ j - C a) ^ i := by
  set P' := P.map (iterateFrobenius S p j)
  set Q := taylor a P'
  have h1 : P ^ p ^ j = expand S (p ^ j) P' := by
    rw [← map_iterateFrobenius_expand, map_expand]
  have h2 : P' = Q.comp (X - C a) := by
    have : taylor (-a) Q = P' := by rw [taylor_taylor, neg_add_cancel, taylor_zero]
    rw [← this, taylor_apply, sub_eq_add_neg, C_neg]
  rw [h1, h2, comp, eval₂_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, map_sub, expand_C, expand_C, expand_X]

end

end Desingularization.SemistableReduction.RegularModels.ChartExpansion.LeadingTermCount
