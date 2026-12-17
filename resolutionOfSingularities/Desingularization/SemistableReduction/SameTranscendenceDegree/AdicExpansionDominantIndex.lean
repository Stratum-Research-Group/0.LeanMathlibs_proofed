import Desingularization.SemistableReduction.SameTranscendenceDegree.AdicExpansion
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.GoodCharts.AdicExpansion
open Desingularization.SemistableReduction.GoodCharts

variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0}

theorem valuation_pos {x : Ω} (h : x ≠ 0) : 0 < w x := pos_iff_ne_zero.2 ((w.ne_zero_iff).2 h)

theorem taylor_iterateFrobenius_coeff_zero_dominates (p : ℕ) [Fact p.Prime] [CharP Ω p] [IsAlgClosed Ω] (hT : TopDominantIndexCalculus Ω w)
    {T a : Ω} {j : ℕ} (hσ : 0 < w (T ^ p ^ j - a)) (P : Polynomial Ω) (hP : P ≠ 0)
    (hroot : ∀ τ, P.eval τ = 0 → w (T ^ p ^ j - a) < w (T - τ) ^ p ^ j) :
    (taylor a (P.map (iterateFrobenius Ω p j))).coeff 0 ≠ 0 ∧
    ∀ i, 0 < i → w ((taylor a (P.map (iterateFrobenius Ω p j))).coeff i) * w (T ^ p ^ j - a) ^ i <
      w ((taylor a (P.map (iterateFrobenius Ω p j))).coeff 0) := by
  set σ := w (T ^ p ^ j - a) with hσdef
  set Q := taylor a (P.map (iterateFrobenius Ω p j)) with hQdef
  have hq : 0 < p ^ j := pow_pos (Fact.out : p.Prime).pos j
  have hQ : Q ≠ 0 := by
    rw [hQdef, Ne, taylor_eq_zero]; exact Polynomial.map_ne_zero hP
  obtain ⟨n, γ, hγ, hn⟩ := (hT σ hσ).2.2.2.2.1 Q hQ
  have hcnt := ((hT σ hσ).2.2.2.2.2.1 Q n γ hn).2
  have hroots : ∀ Y ∈ Q.roots, σ < w Y := by
    intro Y hY
    rw [mem_roots hQ, IsRoot.def, hQdef, taylor_eval] at hY
    obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_pow_nat_eq (Y + a) hq
    have h1 : P.eval τ = 0 := by
      have h3 : (P.map (iterateFrobenius Ω p j)).eval (iterateFrobenius Ω p j τ) =
          iterateFrobenius Ω p j (P.eval τ) := by
        rw [eval_map, eval₂_hom]
      rw [iterateFrobenius_def, iterateFrobenius_def, hτ, hY] at h3
      exact (pow_eq_zero_iff hq.ne').1 h3.symm
    have h2 := hroot τ h1
    rw [← map_pow, sub_pow_char_pow, hτ] at h2
    by_contra hc
    rw [not_lt] at hc
    have h4 : w (T ^ p ^ j - (Y + a)) ≤ σ := by
      have h5 : T ^ p ^ j - (Y + a) = (T ^ p ^ j - a) - Y := by ring
      rw [h5]
      exact le_trans (w.map_sub _ _) (max_le le_rfl hc)
    exact absurd h2 (not_lt.2 h4)
  have hn0 : n = 0 := by
    rw [← hcnt]; unfold rootCount
    simp only [Multiset.card_eq_zero, Multiset.filter_eq_nil]
    intro Y hY; exact not_le.2 (hroots Y hY)
  subst hn0
  obtain ⟨h1, h2, h3⟩ := hn
  simp only [Polynomial.coeff_coe, pow_zero, mul_one] at h1 h3
  refine ⟨fun h0 => ?_, fun i hi => ?_⟩
  · rw [h0, map_zero] at h1; exact hγ.ne h1
  · rw [h1]; exact h3 i hi

theorem exists_isTopDominantIndex_of_adic_expansion {S : Type*} [CommRing S] (hT : TopDominantIndexCalculus Ω w) (ι : S →+* Ω) (hι : Function.Injective ι)
    (H : Polynomial S →+* PowerSeries Ω) {r σ : ℝ≥0} (hr : 0 < r) (hσ : 0 < σ) {e q D m : ℕ}
    (hq : 0 < q) (he : 0 < e) (G ψ : Polynomial S) (Pi : ℕ → Polynomial S)
    (hψ : ψ = ∑ k ∈ Finset.range D, Pi k * G ^ k) (n : ℕ → ℕ → S) (Dk : ℕ → ℕ)
    (hfrob : ∀ k, Pi k ^ q = ∑ i ∈ Finset.range (Dk k), C (n k i) * G ^ i) (hDk : ∀ k, 0 < Dk k)
    (Z : Finset ℕ) (hZ : ∀ k, k ∈ Z ↔ k ∈ Finset.range D ∧ Pi k ≠ 0)
    (hdom0 : ∀ k ∈ Z, ι (n k 0) ≠ 0)
    (hdom : ∀ k ∈ Z, ∀ i, 0 < i → w (ι (n k i)) * σ ^ i < w (ι (n k 0)))
    (hg : IsTopDominantIndex w r (H G) e σ)
    (hN : ∀ k ∈ Z, ∀ i ∈ Finset.range (Dk k), ι (n k i) ≠ 0 →
      IsTopDominantIndex w r (H (C (n k i))) 0 (w (ι (n k i))))
    (hex : ∀ k, H (Pi k) ≠ 0 → ∃ n γ, 0 < γ ∧ IsTopDominantIndex w r (H (Pi k)) n γ)
    (hm : m ∈ Z) (hV : ∀ k ∈ Z, w (ι (n k 0)) * (σ ^ k) ^ q ≤ w (ι (n m 0)) * (σ ^ m) ^ q)
    (hV' : ∀ k ∈ Z, m < k → w (ι (n k 0)) * (σ ^ k) ^ q < w (ι (n m 0)) * (σ ^ m) ^ q) :
    ∃ γ, 0 < γ ∧ IsTopDominantIndex w r (H ψ) (e * m) γ := by
  have hπ : ∀ k, ∃ π : ℝ≥0, k ∈ Z → 0 < π ∧ π ^ q = w (ι (n k 0)) ∧ IsTopDominantIndex w r (H (Pi k)) 0 π := by
    intro k
    by_cases hk : k ∈ Z
    · obtain ⟨π, h1, h2, h3⟩ := exists_isTopDominantIndex_zero_of_pow_eq_sum hT hr hσ hq (hDk k) (H (Pi k)) (H G)
        (fun i => H (C (n k i))) (fun i => w (ι (n k i))) hg
        (by rw [← map_pow, hfrob k, map_sum]; simp only [map_mul, map_pow])
        (hN k hk 0 (Finset.mem_range.2 (hDk k)) (hdom0 k hk)) (valuation_pos (hdom0 k hk))
        (fun i hi hi0 => by
          by_cases h0 : ι (n k i) = 0
          · left
            have h5 : n k i = 0 := hι (by rw [h0, map_zero])
            simp only [h5, map_zero]
          · exact Or.inr ⟨valuation_pos h0, hN k hk i hi h0, hdom k hk i (Nat.pos_of_ne_zero hi0)⟩)
        (hex k)
      exact ⟨π, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose π hπ using hπ
  have hpow : ∀ k ∈ Z, (π k * σ ^ k) ^ q = w (ι (n k 0)) * (σ ^ k) ^ q := by
    intro k hk; rw [mul_pow, (hπ k hk).2.1]
  have key := isTopDominantIndex_sum_mul_pow hT hr hσ he (fun k => H (Pi k)) (H G) π Z hg
    (fun k hk => ((hZ k).1 hk).1)
    (fun k hk hkZ => by
      have h5 : Pi k = 0 := by
        by_contra h6; exact hkZ ((hZ k).2 ⟨hk, h6⟩)
      simp only [h5, map_zero])
    (fun k hk => ⟨(hπ k hk).1, (hπ k hk).2.2⟩) hm
    (fun k hk => by
      rw [← pow_le_pow_iff_left₀ zero_le zero_le hq.ne', hpow k hk, hpow m hm]
      exact hV k hk)
    (fun k hk hmk => by
      rw [← pow_lt_pow_iff_left₀ zero_le zero_le hq.ne', hpow k hk, hpow m hm]
      exact hV' k hk hmk)
  refine ⟨π m * σ ^ m, mul_pos (hπ m hm).1 (pow_pos hσ m), ?_⟩
  rw [hψ, map_sum]
  simpa only [map_mul, map_pow] using key

end Desingularization.SemistableReduction.GoodCharts.AdicExpansion
