import Mathlib

open scoped TensorProduct

namespace LargeCharacteristic

namespace LocalInvariant

theorem tensorMaximal_unique {V V₂ D : Type*} [CommRing V] [CommRing V₂] [IsLocalRing V₂] [CommRing D]
    [Algebra V V₂] [Algebra V D] [Module.Finite V₂ (V₂ ⊗[V] D)] (y : Ideal D) [y.IsPrime]
    (hq : (IsLocalRing.maximalIdeal V₂).comap (algebraMap V V₂) = y.comap (algebraMap V D))
    (h1 : ∀ w : V₂, ∃ a s : V, s ∉ y.comap (algebraMap V D) ∧
      algebraMap V V₂ s * w - algebraMap V V₂ a ∈ IsLocalRing.maximalIdeal V₂)
    (huniq : ∀ y' : Ideal D, y'.IsPrime → y'.comap (algebraMap V D) = y.comap (algebraMap V D) →
      y' = y)
    (N N' : Ideal (V₂ ⊗[V] D)) [N.IsMaximal] [N'.IsMaximal] : N = N' := by
  classical
  let iL : V₂ →+* V₂ ⊗[V] D := algebraMap V₂ (V₂ ⊗[V] D)
  let iR : D →+* V₂ ⊗[V] D := (Algebra.TensorProduct.includeRight : D →ₐ[V] V₂ ⊗[V] D).toRingHom
  have hiR : ∀ d : D, iR d = (1 : V₂) ⊗ₜ[V] d := fun d => rfl
  have hiL : ∀ v : V₂, iL v = v ⊗ₜ[V] (1 : D) := fun v => rfl
  have hq1 : (1 : V) ∉ y.comap (algebraMap V D) := by
    rw [Ideal.mem_comap, map_one]
    exact (Ideal.IsPrime.ne_top inferInstance) ∘ (Ideal.eq_top_iff_one _).mpr

  have hi : ∀ e : V₂ ⊗[V] D, ∃ s : V, s ∉ y.comap (algebraMap V D) ∧ ∃ d : D,
      s • e - (1 : V₂) ⊗ₜ[V] d ∈ (IsLocalRing.maximalIdeal V₂).map iL := by
    intro e
    induction e using TensorProduct.induction_on with
    | zero => exact ⟨1, hq1, 0, by simp⟩
    | tmul w d =>
      obtain ⟨a, s, hs, hw⟩ := h1 w
      refine ⟨s, hs, a • d, ?_⟩
      have e1 : s • (w ⊗ₜ[V] d) - (1 : V₂) ⊗ₜ[V] (a • d) =
          iL (algebraMap V V₂ s * w - algebraMap V V₂ a) * ((1 : V₂) ⊗ₜ[V] d) := by
        rw [hiL, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, TensorProduct.sub_tmul,
          TensorProduct.smul_tmul', ← TensorProduct.smul_tmul, Algebra.smul_def, Algebra.smul_def,
          mul_one]
      rw [e1]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hw)
    | add e₁ e₂ ih₁ ih₂ =>
      obtain ⟨s₁, hs₁, d₁, h₁⟩ := ih₁
      obtain ⟨s₂, hs₂, d₂, h₂⟩ := ih₂
      refine ⟨s₁ * s₂, fun h => ?_, s₂ • d₁ + s₁ • d₂, ?_⟩
      · rcases (Ideal.IsPrime.mem_or_mem inferInstance h) with h | h
        · exact hs₁ h
        · exact hs₂ h
      · have e1 : (s₁ * s₂) • (e₁ + e₂) - (1 : V₂) ⊗ₜ[V] (s₂ • d₁ + s₁ • d₂) =
            s₂ • (s₁ • e₁ - (1 : V₂) ⊗ₜ[V] d₁) + s₁ • (s₂ • e₂ - (1 : V₂) ⊗ₜ[V] d₂) := by
          rw [TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul, smul_sub,
            smul_sub, smul_add]
          simp only [mul_smul]
          rw [smul_comm s₁ s₂ e₁]
          abel
        rw [e1]
        refine Ideal.add_mem _ ?_ ?_
        · rw [Algebra.smul_def]
          exact Ideal.mul_mem_left _ _ h₁
        · rw [Algebra.smul_def]
          exact Ideal.mul_mem_left _ _ h₂

  have hover : ∀ M : Ideal (V₂ ⊗[V] D), M.IsMaximal →
      (IsLocalRing.maximalIdeal V₂).map iL ≤ M ∧ M.comap iR = y := by
    intro M hM
    have hcm : (M.comap iL).IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal M
    have hc : M.comap iL = IsLocalRing.maximalIdeal V₂ := IsLocalRing.eq_maximalIdeal hcm
    refine ⟨Ideal.map_le_iff_le_comap.mpr hc.ge, huniq _ (Ideal.comap_isPrime iR M) ?_⟩
    ext a
    rw [Ideal.mem_comap, Ideal.mem_comap, ← hq, Ideal.mem_comap, ← hc, Ideal.mem_comap]
    have : iR (algebraMap V D a) = iL (algebraMap V V₂ a) := by
      rw [hiR, hiL, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    rw [this]
  have hmem : ∀ M : Ideal (V₂ ⊗[V] D), M.IsMaximal → ∀ e s d, s ∉ y.comap (algebraMap V D) →
      s • e - (1 : V₂) ⊗ₜ[V] d ∈ (IsLocalRing.maximalIdeal V₂).map iL → (e ∈ M ↔ d ∈ y) := by
    intro M hM e s d hs hsd
    obtain ⟨hle, hy⟩ := hover M hM
    have hunit : IsUnit (iL (algebraMap V V₂ s)) := by
      refine IsUnit.map iL ?_
      by_contra hnu
      apply hs
      rw [← hq, Ideal.mem_comap]
      exact (IsLocalRing.mem_maximalIdeal _).mpr hnu
    have hse : s • e = iL (algebraMap V V₂ s) * e := by
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply V V₂ (V₂ ⊗[V] D)]
    have h2 : e ∈ M ↔ (1 : V₂) ⊗ₜ[V] d ∈ M := by
      constructor
      · intro he
        have h3 : s • e ∈ M := by rw [hse]; exact Ideal.mul_mem_left _ _ he
        have := Ideal.sub_mem _ h3 (hle hsd)
        rwa [sub_sub_cancel] at this
      · intro hd
        have h3 : s • e ∈ M := by
          have := Ideal.add_mem _ (hle hsd) hd
          rwa [sub_add_cancel] at this
        rw [hse] at h3
        obtain ⟨u, hu⟩ := hunit
        rw [← hu] at h3
        have := Ideal.mul_mem_left M (↑u⁻¹ : V₂ ⊗[V] D) h3
        rwa [← mul_assoc, Units.inv_mul, one_mul] at this
    rw [h2, ← hiR, ← Ideal.mem_comap, hy]
  ext e
  obtain ⟨s, hs, d, hsd⟩ := hi e
  rw [hmem N inferInstance e s d hs hsd, hmem N' inferInstance e s d hs hsd]

end LocalInvariant

end LargeCharacteristic
