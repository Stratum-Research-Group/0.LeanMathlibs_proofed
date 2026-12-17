import LargeCharacteristic.Foundations.CoefficientFields

noncomputable section

namespace LargeCharacteristic

theorem sepIndep_exists {K L ι τ : Type*} [Field K] [AddCommGroup L] [Module K L] [Fintype τ]
    [Nonempty ι] (F : ι → Subfield K) (P : Subfield K)
    (hdir : ∀ i j, ∃ l, F l ≤ F i ∧ F l ≤ F j)
    (hP : ∀ x, (∀ i, x ∈ F i) → x ∈ P) (v : τ → L)
    (hv : ∀ c : τ → K, (∀ t, c t ∈ P) → ∑ t, c t • v t = 0 → ∀ t, c t = 0) :
    ∃ i, ∀ c : τ → K, (∀ t, c t ∈ F i) → ∑ t, c t • v t = 0 → ∀ t, c t = 0 := by
  classical
  have key : ∀ I : Finset τ, ∃ i, ∀ c : τ → K, (∀ t, c t ∈ F i) → (∀ t, t ∉ I → c t = 0) →
      ∑ t, c t • v t = 0 → ∀ t, c t = 0 := by
    intro I
    refine Finset.induction_on I ?_ ?_
    · obtain ⟨i⟩ := ‹Nonempty ι›
      exact ⟨i, fun c _ hI _ t => hI t (by simp)⟩
    · intro j I hj ih
      obtain ⟨i₀, hi₀⟩ := ih
      by_contra hne
      have hne' : ∀ i, ∃ c : τ → K, (∀ t, c t ∈ F i) ∧ (∀ t, t ∉ insert j I → c t = 0) ∧
          ∑ t, c t • v t = 0 ∧ ∃ t, c t ≠ 0 := by
        intro i
        by_contra h
        apply hne
        refine ⟨i, fun c hc hJ hs t => ?_⟩
        by_contra hct
        exact h ⟨c, hc, hJ, hs, t, hct⟩
      have norm : ∀ l, F l ≤ F i₀ → ∃ d : τ → K, (∀ t, d t ∈ F l) ∧
          (∀ t, t ∉ insert j I → d t = 0) ∧ ∑ t, d t • v t = 0 ∧ d j = 1 := by
        intro l hl
        obtain ⟨c, hcF, hcJ, hcs, t₀, ht₀⟩ := hne' l
        have hcj : c j ≠ 0 := by
          intro h0
          apply ht₀
          refine hi₀ c (fun t => hl (hcF t)) (fun t ht => ?_) hcs t₀
          by_cases htj : t = j
          · rw [htj]; exact h0
          · exact hcJ t (by simp [htj, ht])
        refine ⟨fun t => (c j)⁻¹ * c t, fun t => (F l).mul_mem ((F l).inv_mem (hcF j)) (hcF t),
          fun t ht => by simp [hcJ t ht], ?_, inv_mul_cancel₀ hcj⟩
        simp only [mul_smul, ← Finset.smul_sum, hcs, smul_zero]
      obtain ⟨d, hdF, hdJ, hds, hdj⟩ := norm i₀ le_rfl
      have hall : ∀ i t, d t ∈ F i := by
        intro i t
        obtain ⟨l, hli, hl0⟩ := hdir i i₀
        obtain ⟨d₁, hd₁F, hd₁J, hd₁s, hd₁j⟩ := norm l hl0
        have he := hi₀ (fun t => d t - d₁ t) (fun t => (F i₀).sub_mem (hdF t) (hl0 (hd₁F t)))
          (fun t ht => by
            by_cases htj : t = j
            · rw [htj, hdj, hd₁j, sub_self]
            · have ht' : t ∉ insert j I := by simp [htj, ht]
              rw [hdJ t ht', hd₁J t ht', sub_self])
          (by simp only [sub_smul, Finset.sum_sub_distrib, hds, hd₁s, sub_self]) t
        have : d t = d₁ t := sub_eq_zero.mp he
        rw [this]
        exact hli (hd₁F t)
      have h0 := hv d (fun t => hP _ (fun i => hall i t)) hds j
      rw [hdj] at h0
      exact one_ne_zero h0
  obtain ⟨i, hi⟩ := key Finset.univ
  exact ⟨i, fun c hc hs => hi c hc (fun t ht => absurd (Finset.mem_univ t) ht) hs⟩

end LargeCharacteristic
