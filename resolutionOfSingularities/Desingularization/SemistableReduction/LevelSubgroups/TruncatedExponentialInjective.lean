import Desingularization.SemistableReduction.LevelSubgroups.TruncatedExponentialProduct
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.TruncatedExponential

variable {p : ℕ} [Fact p.Prime] {κ B R : Type u} [Field κ] [CharP κ p] [CommRing B] [Algebra κ B]
  [CommRing R] [Algebra κ R] [Algebra B R] [IsScalarTower κ B R]
  {L : ℕ → Submodule B R} {K : ℕ} {ι : Fin K → Type} [∀ k, Fintype (ι k)] {b : ∀ k : Fin K, ι k → R}

lemma eq_zero_of_prodTruncatedExp_eq_one (h : IsAdaptedNilpotentFiltration p L K ι b) (t : (Σ k, ι k) → B) (h1 : prodTruncatedExp p κ b t = 1) : t = 0 := by
  classical
  have key : ∀ n, n ≤ K → ∀ i : (Σ k, ι k), (i.1 : ℕ) < n → t i = 0 := by
    intro n
    induction n with
    | zero => intro _ i hi; omega
    | succ n ih =>
      intro hn i hi
      have ih' := ih (by omega)
      obtain ⟨k, hkn⟩ : ∃ k : Fin K, (k : ℕ) = n := ⟨⟨n, by omega⟩, rfl⟩
      subst hkn
      have hc := prodTruncatedExp_sub_one_sub_sum_mem (κ := κ) h k t ih'
      rw [h1, sub_self, zero_sub] at hc
      have h2 := h.ind k _ (by have := Submodule.neg_mem _ hc; rwa [neg_neg] at this)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
      · exact ih' i hi
      · obtain ⟨k', j⟩ := i
        have : k' = k := Fin.ext hi
        subst this
        exact congrFun h2 j
  funext i
  exact key K le_rfl i i.1.2

lemma prodTruncatedExp_injective (h : IsAdaptedNilpotentFiltration p L K ι b) : Function.Injective (prodTruncatedExp p κ (B := B) b) := by
  intro t t' h'
  have : prodTruncatedExp p κ b (t - t') = 1 := by
    rw [sub_eq_add_neg, prodTruncatedExp_add h, h', ← prodTruncatedExp_add h, add_neg_cancel, prodTruncatedExp_zero]
  exact sub_eq_zero.mp (eq_zero_of_prodTruncatedExp_eq_one h _ this)

lemma exists_prodTruncatedExp_eq_one_add (h : IsAdaptedNilpotentFiltration p L K ι b) : ∀ x ∈ L 1, ∃ t : (Σ k, ι k) → B, prodTruncatedExp p κ b t = 1 + x := by
  classical
  have key : ∀ d k, K ≤ k + d → ∀ x ∈ L (k + 1), ∃ t : (Σ k, ι k) → B, prodTruncatedExp p κ b t = 1 + x := by
    intro d
    induction d with
    | zero =>
      intro k hk x hx
      have hle : L (k + 1) ≤ L K := (antitone_nat_of_succ_le h.anti) (by omega)
      have : x ∈ L K := hle hx
      rw [h.bot] at this
      refine ⟨0, ?_⟩
      rw [prodTruncatedExp_zero, (Submodule.mem_bot B).mp this, add_zero]
    | succ d ih =>
      intro k hk x hx
      by_cases hkK : K ≤ k
      · exact ih k (by omega) x hx
      · let kk : Fin K := ⟨k, by omega⟩
        obtain ⟨c, hc⟩ := h.ex kk x hx
        let t₀ : (Σ k, ι k) → B := fun i => if hi : i.1 = kk then c (hi ▸ i.2) else 0
        have ht₀ : ∀ i : (Σ k, ι k), (i.1 : ℕ) < kk → t₀ i = 0 := fun i hi => by
          simp only [t₀]; rw [dif_neg (fun h => by rw [h] at hi; exact lt_irrefl _ hi)]
        have hneg : ∀ i : (Σ k, ι k), (i.1 : ℕ) < kk → (-t₀) i = 0 := fun i hi => by
          simp [ht₀ i hi]
        have ht₀k : ∀ j, t₀ ⟨kk, j⟩ = c j := fun j => by simp [t₀]
        set w := ∑ j, c j • b kk j
        have hw' : ∑ j, (-t₀) ⟨kk, j⟩ • b kk j = -w := by
          simp only [Pi.neg_apply, ht₀k, neg_smul, Finset.sum_neg_distrib, w]
        have c1 := prodTruncatedExp_sub_one_sub_sum_mem (κ := κ) h kk (-t₀) hneg
        rw [hw'] at c1
        have hwL : w ∈ L (k + 1) := Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (h.mem kk j)
        set r := prodTruncatedExp p κ b (-t₀) - 1 - -w
        have hx' : (1 + x) * prodTruncatedExp p κ b (-t₀) - 1 ∈ L (k + 1 + 1) := by
          have e : (1 + x) * prodTruncatedExp p κ b (-t₀) - 1 = (x - w) + r + -(x * w) + x * r := by
            simp only [r]; ring
          rw [e]
          have hle : ∀ {i j}, i ≤ j → L j ≤ L i := fun hij => (antitone_nat_of_succ_le h.anti) hij
          refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ hc c1) ?_) ?_
          · exact Submodule.neg_mem _ (hle (by omega) (h.mul _ _ _ _ hx hwL))
          · exact hle (by omega) (h.mul _ _ _ _ hx c1)
        obtain ⟨t', ht'⟩ := ih (k + 1) (by omega) _ hx'
        refine ⟨t' + t₀, ?_⟩
        rw [prodTruncatedExp_add h, ht', add_sub_cancel, mul_assoc, prodTruncatedExp_neg_mul h, mul_one]
  intro x hx
  exact key K 0 (by omega) x hx

end Desingularization.SemistableReduction.AnalyticFrames.TruncatedExponential
