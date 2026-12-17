import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.ApproximationSequence
universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.TensorApproximation

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] (K' : Subfield P) {K : Type*} (η : K → P)

theorem exists_extension {r : ℕ} (h₀ : Fin r → K) (hind0 : InductiveHypothesis K' (fun i => η (h₀ i))) (S : Finset K) :
    ∃ (M : ℕ) (hr : r ≤ M) (h : Fin M → K), (∀ s, h (Fin.castLE hr s) = h₀ s) ∧
      InductiveHypothesis K' (fun i => η (h i)) ∧
      ∀ g ∈ S, ∃ c : Fin M → P, (∀ i, c i ∈ K') ∧ η g = ∑ i, c i * η (h i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨r, le_rfl, h₀, fun s => rfl, hind0, fun g hg => absurd hg (Finset.notMem_empty g)⟩
  | insert g S hgS ih =>
    obtain ⟨M, hr, h, hh, hind, hspan⟩ := ih
    by_cases hg : ∃ c : Fin M → P, (∀ i, c i ∈ K') ∧ η g = ∑ i, c i * η (h i)
    · refine ⟨M, hr, h, hh, hind, fun g' hg' => ?_⟩
      rcases Finset.mem_insert.1 hg' with rfl | hg'
      · exact hg
      · exact hspan g' hg'
    · push Not at hg
      refine ⟨M + 1, hr.trans (Nat.le_succ M), seminorm h g, fun s => ?_,
        fun c hc h0 i => ?_, fun g' hg' => ?_⟩
      · have : (Fin.castLE (hr.trans (Nat.le_succ M)) s) = (Fin.castLE hr s).castSucc :=
          Fin.ext rfl
        rw [this, partialSum_cons, hh]
      · have hl : c (Fin.last M) = 0 := by
          by_contra hl
          rw [Fin.sum_univ_castSucc] at h0
          simp only [partialSum_cons, partialSum_last] at h0
          refine hg (fun i => -(c i.castSucc / c (Fin.last M)))
            (fun i => K'.neg_mem (K'.div_mem (hc _) (hc _))) ?_
          simp only [neg_mul, Finset.sum_neg_distrib, div_mul_eq_mul_div, ← Finset.sum_div]
          rw [neg_div', eq_div_iff hl]
          linear_combination h0
        have h0' : ∑ i, c i.castSucc * η (h i) = 0 := by
          rw [Fin.sum_univ_castSucc] at h0
          simpa [hl] using h0
        refine Fin.lastCases hl (fun i => ?_) i
        exact hind (fun i => c i.castSucc) (fun i => hc _) h0' i
      · rcases Finset.mem_insert.1 hg' with rfl | hg'
        · refine ⟨seminorm 0 1, fun i => Fin.lastCases (by simpa using K'.one_mem)
            (fun i => by simpa using K'.zero_mem) i, ?_⟩
          rw [Fin.sum_univ_castSucc]
          simp
        · obtain ⟨c, hc, hce⟩ := hspan g' hg'
          refine ⟨seminorm c 0, fun i => Fin.lastCases (by simpa using K'.zero_mem)
            (fun i => by simpa using hc i) i, ?_⟩
          rw [Fin.sum_univ_castSucc]
          simp [hce]
end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.TensorApproximation
