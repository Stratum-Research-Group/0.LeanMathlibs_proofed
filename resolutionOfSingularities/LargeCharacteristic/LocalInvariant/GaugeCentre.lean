import LargeCharacteristic.WeightedCentre
import LargeCharacteristic.Gauge

noncomputable section

namespace LargeCharacteristic

namespace LocalInvariant

theorem psi_comp_equiv {N : ℕ} (g : Gauge N) {σ τ : Type*} [Fintype σ] [Fintype τ] (e : σ ≃ τ)
    (w : τ → ℝ) : g.psi (w ∘ e) = g.psi w := by
  unfold Gauge.psi
  rw [← (Equiv.embeddingCongr e.symm (Equiv.refl (Fin N))).iSup_comp]
  congr 1
  ext ι
  exact Fintype.sum_equiv e _ _ fun s => by simp [Equiv.embeddingCongr]

private theorem gaugeCentre_ideal_le_plusIdeal {σ k : Type*} [Fintype σ] [Field k] (C : Centre σ k)
    {a : ℝ} (ha : 0 < a) : C.ideal a ≤ C.plusIdeal := by
  classical
  rw [Centre.ideal, Ideal.span_le]
  rintro _ ⟨b, hb, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, b s ≠ 0 ∧ 0 < C.w s := by
    by_contra h
    push Not at h
    have h0 : exponentWeight C.w b = 0 := by
      unfold exponentWeight
      refine Finset.sum_eq_zero fun s _ => ?_
      by_cases hb0 : b s = 0
      · simp [hb0]
      · simp [le_antisymm (h s hb0) (C.nonneg s)]
    linarith
  show familyMonomial C.Y b ∈ C.plusIdeal
  unfold familyMonomial
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s)]
  exact Ideal.mul_mem_right _ _
    (Ideal.pow_mem_of_mem _ (show C.Y s ∈ C.plusIdeal from
      Ideal.subset_span (Set.mem_image_of_mem C.Y (show s ∈ C.plusIndices from hs.2))) _
      (Nat.pos_of_ne_zero hs.1))

theorem plusIdeal_eq_map {σ τ k k' : Type*} [Fintype σ] [Fintype τ] [Field k] [Field k']
    (C : Centre σ k) (C' : Centre τ k') (θ : MvPowerSeries σ k →+* MvPowerSeries τ k')
    (h : ∀ a : ℝ, C'.ideal a = (C.ideal a).map θ) : C'.plusIdeal = C.plusIdeal.map θ := by
  apply le_antisymm
  · show Ideal.span _ ≤ _
    rw [Ideal.span_le]
    rintro _ ⟨s, hs, rfl⟩
    have h1 : C'.Y s ∈ C'.ideal (C'.w s) := C'.Y_mem_ideal s
    rw [h] at h1
    exact Ideal.map_mono (gaugeCentre_ideal_le_plusIdeal C hs) h1
  · show (Ideal.span _).map θ ≤ _
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    have h1 : θ (C.Y s) ∈ C'.ideal (C.w s) := by
      rw [h]
      exact Ideal.mem_map_of_mem θ (C.Y_mem_ideal s)
    exact gaugeCentre_ideal_le_plusIdeal C' hs h1

end LocalInvariant

end LargeCharacteristic

end
