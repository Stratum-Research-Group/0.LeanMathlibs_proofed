import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.TensorApproximation
universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.TensorApproximation

section
variable {P : Type u} [Field P] (A : Subfield P)

def ExactnessCondition {r : ℕ} (y : Fin r → P) : Prop :=
  ∃ (r' : ℕ) (y' : Fin r' → P) (a : Fin r → Fin r' → P) (b : Fin r' → Fin r → P),
    (∀ s s', a s s' ∈ A) ∧ (∀ s' s, b s' s ∈ A) ∧ (∀ s', y' s' = ∑ s, b s' s * y s) ∧
    (∀ s, y s = ∑ s', a s s' * y' s') ∧
    ∀ α : Fin r' → P, (∀ s', α s' ∈ A) → ∑ s'', α s'' * y' s'' = 0 → ∀ s', α s' = 0

theorem linearIndependent_basis {r : ℕ} (y : Fin r → P) : ExactnessCondition A y := by
  classical
  induction r with
  | zero => exact ⟨0, Fin.elim0, fun s => Fin.elim0 s, fun s => Fin.elim0 s, fun s => Fin.elim0 s,
      fun s => Fin.elim0 s, fun s => Fin.elim0 s, fun s => Fin.elim0 s, fun _ _ _ s => Fin.elim0 s⟩
  | succ r ih =>
    obtain ⟨r', y', a, b, ha, hb, hy', hyy, hind⟩ := ih (fun s => y s.castSucc)
    by_cases h : ∃ α₀ : Fin r' → P, (∀ s', α₀ s' ∈ A) ∧ y (Fin.last r) = ∑ s', α₀ s' * y' s'
    · obtain ⟨α₀, hα₀, h1⟩ := h
      refine ⟨r', y', seminorm a α₀, fun s' => seminorm (b s') 0, fun s s' => ?_, fun s' s => ?_, fun s' => ?_,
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
      refine ⟨r' + 1, seminorm y' (y (Fin.last r)), fun s => Fin.lastCases (seminorm 0 1) (fun i => seminorm (a i) 0) s,
        seminorm (fun s' => seminorm (b s') 0) (seminorm 0 1), fun s s' => ?_, fun s' s => ?_, fun s' => ?_, fun s => ?_,
        fun γ hγ h0 s' => ?_⟩
      · refine Fin.lastCases ?_ (fun i => ?_) s
        · refine Fin.lastCases ?_ (fun i' => ?_) s'
          · simp only [Fin.lastCases_last, partialSum_last]; exact A.one_mem
          · simp only [Fin.lastCases_last, partialSum_cons, Pi.zero_apply]; exact A.zero_mem
        · refine Fin.lastCases ?_ (fun i' => ?_) s'
          · simp only [Fin.lastCases_castSucc, partialSum_last]; exact A.zero_mem
          · simp only [Fin.lastCases_castSucc, partialSum_cons]; exact ha i i'
      · refine Fin.lastCases ?_ (fun i' => ?_) s'
        · refine Fin.lastCases ?_ (fun i => ?_) s
          · rw [partialSum_last, partialSum_last]; exact A.one_mem
          · rw [partialSum_last, partialSum_cons]; exact A.zero_mem
        · refine Fin.lastCases ?_ (fun i => ?_) s
          · rw [partialSum_cons, partialSum_last]; exact A.zero_mem
          · rw [partialSum_cons, partialSum_cons]; exact hb i' i
      · refine Fin.lastCases ?_ (fun i' => ?_) s'
        · rw [Fin.sum_univ_castSucc]; simp
        · rw [Fin.sum_univ_castSucc]; simp [hy' i']
      · refine Fin.lastCases ?_ (fun i => ?_) s
        · rw [Fin.sum_univ_castSucc]; simp
        · rw [Fin.sum_univ_castSucc]; simp [hyy i]
      · have hβ : γ (Fin.last r') = 0 := by
          by_contra hβ
          rw [Fin.sum_univ_castSucc] at h0
          simp only [partialSum_cons, partialSum_last] at h0
          refine h (fun i => -(γ i.castSucc / γ (Fin.last r')))
            (fun i => A.neg_mem (A.div_mem (hγ _) (hγ _))) ?_
          field_simp
          simp only [neg_mul, Finset.sum_neg_distrib, div_mul_eq_mul_div, ← Finset.sum_div]
          rw [neg_div', eq_div_iff hβ]
          linear_combination h0
        have h0' : ∑ i, γ i.castSucc * y' i = 0 := by
          rw [Fin.sum_univ_castSucc] at h0; simpa [hβ] using h0
        refine Fin.lastCases hβ (fun i => ?_) s'
        exact hind (fun i => γ i.castSucc) (fun i => hγ _) h0' i
end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.TensorApproximation
