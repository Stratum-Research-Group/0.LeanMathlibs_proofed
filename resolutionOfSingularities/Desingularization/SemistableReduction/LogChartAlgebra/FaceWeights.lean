import Desingularization.SemistableReduction.LogChartAlgebra.WeightedVertexSetting
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.WeightedVertices

variable {r : ℕ} {ι : Type} [Fintype ι]
variable {Q : AddSubmonoid (Fin r → ℤ)} {G : Finset (Fin r → ℤ)} {φ : ι → ((Fin r → ℤ) →+ ℤ)}
  {W : (Fin r → ℤ) →+ ℤ} {N : ℕ} {Γ : Set (Fin r → ℤ)} {j : Fin r → ℤ}

lemma IsWeightedVertexSetting.weight_eq_zero_of_mem_face (h : IsWeightedVertexSetting Q G φ W N Γ j) (hWj : W j = N) {F : Set (Fin r → ℤ)}
    (hF : IsFace (saturationAddDifferences Q Γ j) F) (hFQ : ∀ a ∈ Q, a ∈ F → a = 0) {f : Fin r → ℤ} (hf : f ∈ F) :
    W f = 0 := by
  have hfM := hF.1 hf
  have h0 := h.weight_nonneg_of_mem_saturationAddDifferences hWj hfM
  have hN0 : (0 : ℤ) < N := by exact_mod_cast h.hN
  by_contra hne
  have h1 : 1 ≤ W f := by omega
  have hx : (N : ℤ) • f - j ∈ saturationAddDifferences Q Γ j :=
    h.mem_saturationAddDifferences_of_nonneg hWj (by rw [map_sub, map_zsmul, hWj, smul_eq_mul]; nlinarith)
      (fun i hi => by
        rw [map_sub, map_zsmul, hi, smul_eq_mul, sub_zero]
        exact mul_nonneg hN0.le (h.functional_nonneg_of_mem_saturationAddDifferences hi hfM))
  have hjF : j ∈ F := hF.2.2.2 j (mem_saturationAddDifferences_of_mem_closureUnionTranslate (mem_closureUnionTranslate_of_mem (h.hΓQ h.hj))) _ hx (by
    have : j + ((N : ℤ) • f - j) = N • f := by rw [natCast_zsmul]; abel
    rw [this]; exact nsmul_mem_of_isFace hF hf N)
  have := hFQ j (h.hΓQ h.hj) hjF
  rw [this, map_zero] at hWj; omega

lemma IsWeightedVertexSetting.exists_mem_functional_eq_zero_iff (h : IsWeightedVertexSetting Q G φ W N Γ j) {F : Set (Fin r → ℤ)} (hF : F ⊆ saturationAddDifferences Q Γ j) :
    ∃ b ∈ Q, ∀ i, φ i b = 0 ↔ (φ i j = 0 ∧ ∀ a ∈ F, φ i a = 0) := by
  classical
  have hjQ := h.hΓQ h.hj
  have hb : ∀ i, ¬ (φ i j = 0 ∧ ∀ a ∈ F, φ i a = 0) → ∃ b, b ∈ Q ∧ 0 < φ i b ∧
      ∀ k, (φ k j = 0 ∧ ∀ a ∈ F, φ k a = 0) → φ k b = 0 := by
    intro i hi
    by_cases hij : φ i j = 0
    · have hi' : ∃ a ∈ F, φ i a ≠ 0 := by
        by_contra hc; push Not at hc; exact hi ⟨hij, hc⟩
      obtain ⟨f, hf, hfi⟩ := hi'
      obtain ⟨n, hn, m, hQm⟩ := exists_nsmul_add_nsmul_mem_of_mem_saturationAddDifferences h.hΓQ (hF hf)
      refine ⟨_, hQm, ?_, fun k hk => by
        rw [map_add, map_nsmul, map_nsmul, hk.1, hk.2 f hf]; simp⟩
      have h1 := (h.hQ _).1 hQm i
      rw [map_add, map_nsmul, map_nsmul, hij, nsmul_zero, add_zero] at h1 ⊢
      rcases h1.lt_or_eq with h2 | h2
      · exact h2
      · exfalso; rw [eq_comm, smul_eq_zero] at h2
        rcases h2 with h2 | h2
        · omega
        · exact hfi h2
    · exact ⟨j, hjQ, lt_of_le_of_ne ((h.hQ j).1 hjQ i) (Ne.symm hij), fun k hk => hk.1⟩
  choose! bb hbQ hbpos hbz using hb
  refine ⟨∑ i ∈ Finset.univ.filter (fun i => ¬ (φ i j = 0 ∧ ∀ a ∈ F, φ i a = 0)), bb i,
    sum_mem fun i hi => hbQ i (Finset.mem_filter.mp hi).2, fun k => ?_⟩
  rw [map_sum]
  constructor
  · intro hsum; by_contra hk
    have hkT : k ∈ Finset.univ.filter (fun i => ¬ (φ i j = 0 ∧ ∀ a ∈ F, φ i a = 0)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
    have := Finset.single_le_sum (f := fun i => φ k (bb i))
      (fun i hi => (h.hQ _).1 (hbQ i (Finset.mem_filter.mp hi).2) k) hkT
    have := hbpos k hk
    omega
  · intro hk; exact Finset.sum_eq_zero fun i hi => hbz i (Finset.mem_filter.mp hi).2 k hk

lemma IsWeightedVertexSetting.exists_weight_eq_zero_one_le_functional (h : IsWeightedVertexSetting Q G φ W N Γ j) (hWj : W j = N)
    (hfac : ∀ i, IsFacetFunctional (Q : Set (Fin r → ℤ)) (φ i)) :
    ∃ y : Fin r → ℤ, W y = 0 ∧ ∀ i, φ i j = 0 → 1 ≤ φ i y := by
  classical
  choose aa haQ ha1 using fun i => (hfac i).2.1
  have hint : ∀ k, 1 ≤ φ k (∑ i, aa i) := by
    intro k; rw [map_sum]
    have := Finset.single_le_sum (f := fun i => φ k (aa i)) (fun i _ => (h.hQ _).1 (haQ i) k)
      (Finset.mem_univ k)
    rw [ha1 k] at this; exact this
  refine ⟨(N : ℤ) • (∑ i, aa i) - W (∑ i, aa i) • j, ?_, fun i hi => ?_⟩
  · rw [map_sub, map_zsmul, map_zsmul, hWj, smul_eq_mul, smul_eq_mul]; ring
  · have hN1 : (1 : ℤ) ≤ N := by exact_mod_cast h.hN
    rw [map_sub, map_zsmul, map_zsmul, hi, smul_eq_mul, smul_eq_mul, mul_zero, sub_zero]
    nlinarith [hint i]

lemma IsWeightedVertexSetting.exists_add_zsmul_mem_saturationAddDifferences (h : IsWeightedVertexSetting Q G φ W N Γ j) (hWj : W j = N) {y : Fin r → ℤ} (hy0 : W y = 0)
    (hy1 : ∀ i, φ i j = 0 → 1 ≤ φ i y) (x : Fin r → ℤ) (hx : 0 ≤ W x) :
    ∃ m : ℤ, x + m • y ∈ saturationAddDifferences Q Γ j ∧ m • y ∈ saturationAddDifferences Q Γ j ∧ W (x + m • y) = W x := by
  have hWm : ∀ m : ℤ, W (m • y) = 0 := fun m => by rw [map_zsmul, hy0, smul_zero]
  refine ⟨((∑ k, (φ k x).natAbs : ℕ) : ℤ), h.mem_saturationAddDifferences_of_nonneg hWj ?_ ?_, h.mem_saturationAddDifferences_of_nonneg hWj ?_ ?_, ?_⟩
  · rw [map_add, hWm, add_zero]; exact hx
  · intro i hi
    rw [map_add, map_zsmul, smul_eq_mul]
    have := neg_le_sum_natAbs (fun k => φ k x) i
    have := hy1 i hi
    nlinarith
  · rw [hWm]
  · intro i hi
    rw [map_zsmul, smul_eq_mul]
    exact mul_nonneg (by positivity) (by linarith [hy1 i hi])
  · rw [map_add, hWm, add_zero]

end Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.WeightedVertices
