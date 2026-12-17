import Desingularization.LogResolution.PurelyInseparableApproximation.ApproxOrthogonalFamily
universe u
namespace Desingularization.LogResolution.DeckTransformations.FrobeniusSpan

section
variable {P : Type u} [Field P] (A : Subfield P)

def HasIndependentSpanningFamily {r : ℕ} (y : Fin r → P) : Prop :=
  ∃ (r' : ℕ) (y' : Fin r' → P) (a : Fin r → Fin r' → P) (b : Fin r' → Fin r → P),
    (∀ s s', a s s' ∈ A) ∧ (∀ s' s, b s' s ∈ A) ∧ (∀ s', y' s' = ∑ s, b s' s * y s) ∧
    (∀ s, y s = ∑ s', a s s' * y' s') ∧
    ∀ α : Fin r' → P, (∀ s', α s' ∈ A) → ∑ s'', α s'' * y' s'' = 0 → ∀ s', α s' = 0

theorem hasIndependentSpanningFamily {r : ℕ} (y : Fin r → P) : HasIndependentSpanningFamily A y := by
  classical
  induction r with
  | zero => exact ⟨0, Fin.elim0, fun s => Fin.elim0 s, fun s => Fin.elim0 s, fun s => Fin.elim0 s,
      fun s => Fin.elim0 s, fun s => Fin.elim0 s, fun s => Fin.elim0 s, fun _ _ _ s => Fin.elim0 s⟩
  | succ r ih =>
    obtain ⟨r', y', a, b, ha, hb, hy', hyy, hind⟩ := ih (fun s => y s.castSucc)
    by_cases h : ∃ α₀ : Fin r' → P, (∀ s', α₀ s' ∈ A) ∧ y (Fin.last r) = ∑ s', α₀ s' * y' s'
    · obtain ⟨α₀, hα₀, h1⟩ := h
      refine ⟨r', y', snoc a α₀, fun s' => snoc (b s') 0, fun s s' => ?_, fun s' s => ?_, fun s' => ?_,
        fun s => ?_, hind⟩
      · refine Fin.lastCases ?_ (fun i => ?_) s
        · simpa using hα₀ s'
        · simpa using ha i s'
      · refine Fin.lastCases ?_ (fun i => ?_) s
        · simpa using A.zero_mem
        · simpa using hb s' i
      · rw [Fin.sum_univ_castSucc]; simp [hy' s']
      · refine Fin.lastCases ?_ (fun i => ?_) s
        · simpa using h1
        · simpa using hyy i
    · push Not at h
      refine ⟨r' + 1, snoc y' (y (Fin.last r)), fun s => Fin.lastCases (snoc 0 1) (fun i => snoc (a i) 0) s,
        snoc (fun s' => snoc (b s') 0) (snoc 0 1), fun s s' => ?_, fun s' s => ?_, fun s' => ?_, fun s => ?_,
        fun γ hγ h0 s' => ?_⟩
      · refine Fin.lastCases ?_ (fun i => ?_) s
        · refine Fin.lastCases ?_ (fun i' => ?_) s'
          · simp only [Fin.lastCases_last, snoc_last]; exact A.one_mem
          · simp only [Fin.lastCases_last, snoc_castSucc, Pi.zero_apply]; exact A.zero_mem
        · refine Fin.lastCases ?_ (fun i' => ?_) s'
          · simp only [Fin.lastCases_castSucc, snoc_last]; exact A.zero_mem
          · simp only [Fin.lastCases_castSucc, snoc_castSucc]; exact ha i i'
      · refine Fin.lastCases ?_ (fun i' => ?_) s'
        · refine Fin.lastCases ?_ (fun i => ?_) s
          · rw [snoc_last, snoc_last]; exact A.one_mem
          · rw [snoc_last, snoc_castSucc]; exact A.zero_mem
        · refine Fin.lastCases ?_ (fun i => ?_) s
          · rw [snoc_castSucc, snoc_last]; exact A.zero_mem
          · rw [snoc_castSucc, snoc_castSucc]; exact hb i' i
      · refine Fin.lastCases ?_ (fun i' => ?_) s'
        · rw [Fin.sum_univ_castSucc]; simp
        · rw [Fin.sum_univ_castSucc]; simp [hy' i']
      · refine Fin.lastCases ?_ (fun i => ?_) s
        · rw [Fin.sum_univ_castSucc]; simp
        · rw [Fin.sum_univ_castSucc]; simp [hyy i]
      · have hβ : γ (Fin.last r') = 0 := by
          by_contra hβ
          rw [Fin.sum_univ_castSucc] at h0
          simp only [snoc_castSucc, snoc_last] at h0
          refine h (fun i => -(γ i.castSucc / γ (Fin.last r'))) (fun i => A.neg_mem (A.div_mem (hγ _) (hγ _))) ?_
          field_simp
          simp only [neg_mul, Finset.sum_neg_distrib, div_mul_eq_mul_div, ← Finset.sum_div]
          rw [neg_div', eq_div_iff hβ]
          linear_combination h0
        have h0' : ∑ i, γ i.castSucc * y' i = 0 := by
          rw [Fin.sum_univ_castSucc] at h0; simpa [hβ] using h0
        refine Fin.lastCases hβ (fun i => ?_) s'
        exact hind (fun i => γ i.castSucc) (fun i => hγ _) h0' i
end

end Desingularization.LogResolution.DeckTransformations.FrobeniusSpan
