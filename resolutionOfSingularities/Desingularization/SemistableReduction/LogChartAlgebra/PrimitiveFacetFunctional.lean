import Desingularization.SemistableReduction.LogChartAlgebra.FaceWeights
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.WeightedVertices

variable {r : ℕ} {ι : Type} [Fintype ι]
variable {Q : AddSubmonoid (Fin r → ℤ)} {G : Finset (Fin r → ℤ)} {φ : ι → ((Fin r → ℤ) →+ ℤ)}
  {W : (Fin r → ℤ) →+ ℤ} {N : ℕ} {Γ : Set (Fin r → ℤ)} {j : Fin r → ℤ}

lemma eq_one_of_mul_eq_one_of_nonneg {a m : ℤ} (hm : 0 ≤ m) (h : a * m = 1) : m = 1 := by
  exact Int.eq_one_of_dvd_one hm (Dvd.intro_left a h)

lemma IsWeightedVertexSetting.isFacetFunctional_primitive_weight (h : IsWeightedVertexSetting Q G φ W N Γ j) (hWj : W j = N)
    (hfac : ∀ i, IsFacetFunctional (Q : Set (Fin r → ℤ)) (φ i)) {c : ℕ} (hc : 0 < c)
    {ψ₀ : (Fin r → ℤ) →+ ℤ} (hψ : ∀ a, (c : ℤ) * ψ₀ a = W a) {x₀ : Fin r → ℤ} (hx₀ : ψ₀ x₀ = 1) :
    IsFacetFunctional (saturationAddDifferences Q Γ j) ψ₀ := by
  obtain ⟨y, hy0, hy1⟩ := h.exists_weight_eq_zero_one_le_functional hWj hfac
  have hc0 : (0 : ℤ) < c := by exact_mod_cast hc
  have hcan : ∀ p q : ℤ, (c : ℤ) * p = (c : ℤ) * q → p = q := fun p q hpq =>
    mul_left_cancel₀ hc0.ne' hpq
  refine ⟨fun a ha => ?_, ?_, fun b hb => ?_⟩
  · have := h.weight_nonneg_of_mem_saturationAddDifferences hWj ha
    rw [← hψ] at this; exact (mul_nonneg_iff_of_pos_left hc0).mp this
  · have hWx : W x₀ = c := by rw [← hψ, hx₀, mul_one]
    obtain ⟨m, hM, -, hWm⟩ := h.exists_add_zsmul_mem_saturationAddDifferences hWj hy0 hy1 x₀ (by rw [hWx]; exact hc0.le)
    refine ⟨_, hM, hcan _ _ ?_⟩
    rw [hψ, hWm, hWx, mul_one]
  · have hWb : W b = 0 := by rw [← hψ, hb, mul_zero]
    obtain ⟨m, hM, hM2, hWm⟩ := h.exists_add_zsmul_mem_saturationAddDifferences hWj hy0 hy1 b (by rw [hWb])
    refine ⟨_, hM, _, hM2, hcan _ _ ?_, hcan _ _ ?_, by abel⟩
    · rw [hψ, hWm, hWb, mul_zero]
    · rw [hψ, map_zsmul, hy0, smul_zero, mul_zero]

lemma IsWeightedVertexSetting.eq_primitive_or_eq_functional_of_isFacetFunctional (hFk : Desingularization.CommutativeAlgebraAndCones.RationalCones.FarkasLemma) (h : IsWeightedVertexSetting Q G φ W N Γ j) (hWj : W j = N)
    (hfac : ∀ i, IsFacetFunctional (Q : Set (Fin r → ℤ)) (φ i)) {c : ℕ} (hc : 0 < c)
    {ψ₀ : (Fin r → ℤ) →+ ℤ} (hψ : ∀ a, (c : ℤ) * ψ₀ a = W a) {x₀ : Fin r → ℤ} (hx₀ : ψ₀ x₀ = 1)
    {ψ : (Fin r → ℤ) →+ ℤ} (hψf : IsFacetFunctional (saturationAddDifferences Q Γ j) ψ) :
    ψ = ψ₀ ∨ ∃ i, φ i j = 0 ∧ ψ = φ i := by
  obtain ⟨hψ0, ⟨a₁, ha₁M, ha₁⟩, hker⟩ := hψf
  have hjQ := h.hΓQ h.hj
  have hjM : j ∈ saturationAddDifferences Q Γ j := mem_saturationAddDifferences_of_mem_closureUnionTranslate (mem_closureUnionTranslate_of_mem hjQ)
  have hNq : (0 : ℚ) < N := by exact_mod_cast h.hN
  obtain ⟨t, ht⟩ : ∃ t : ℚ, t = (ψ j : ℚ) / N := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht]; exact div_nonneg (by exact_mod_cast hψ0 j hjM) hNq.le
  let u : (Fin r → ℤ) →+ ℚ := AddMonoidHom.mk' (fun x => (ψ x : ℚ) - t * (W x : ℚ))
    (by intro a b; simp only [map_add]; push_cast; ring)
  have hu : ∀ x, (∀ i, 0 ≤ φ i x) → 0 ≤ u x := by
    intro x hx
    have hxQ : x ∈ Q := (h.hQ x).2 hx
    have h1 := hψ0 _ (mem_saturationAddDifferences_of_mem_closureUnionTranslate (h.nsmul_sub_weight_smul_mem_closureUnionTranslate hxQ))
    rw [map_sub, map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul] at h1
    have hq : (0 : ℚ) ≤ N * ψ x - W x * ψ j := by exact_mod_cast h1
    show 0 ≤ (ψ x : ℚ) - t * W x
    have : (ψ x : ℚ) - t * W x = (N * ψ x - W x * ψ j) / N := by rw [ht]; field_simp
    rw [this]; exact div_nonneg hq hNq.le
  obtain ⟨cc, hcc0, hcc⟩ := exists_nonneg_coeffs_of_nonneg_on_cone hFk φ u hu
  have hdec : ∀ x, (ψ x : ℚ) = t * W x + ∑ i, cc i * φ i x := by
    intro x; have := hcc x; simp only [u, AddMonoidHom.mk'_apply] at this; linarith
  have hφj : ∀ i, (0 : ℚ) ≤ φ i j := fun i => by exact_mod_cast (h.hQ j).1 hjQ i
  have hsumj : ∑ i, cc i * (φ i j : ℚ) = 0 := by
    have h1 := hdec j
    have h2 : t * (W j : ℚ) = ψ j := by rw [ht, hWj]; push_cast; field_simp
    linarith
  have htermj : ∀ i, cc i * (φ i j : ℚ) = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hcc0 i) (hφj i))).mp hsumj i
      (Finset.mem_univ i)
  have hφj0 : ∀ i, cc i ≠ 0 → φ i j = 0 := fun i hi => by
    have := htermj i; rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd h1 hi
    · exact_mod_cast h1
  have hnn : ∀ i, ∀ x ∈ saturationAddDifferences Q Γ j, 0 ≤ cc i * (φ i x : ℚ) := fun i x hx => by
    by_cases hi : cc i = 0
    · rw [hi, zero_mul]
    · exact mul_nonneg (hcc0 i) (by exact_mod_cast h.functional_nonneg_of_mem_saturationAddDifferences (hφj0 i hi) hx)
  have hnW : ∀ x ∈ saturationAddDifferences Q Γ j, 0 ≤ t * (W x : ℚ) := fun x hx =>
    mul_nonneg ht0 (by exact_mod_cast h.weight_nonneg_of_mem_saturationAddDifferences hWj hx)
  have hK : ∀ x ∈ saturationAddDifferences Q Γ j, ψ x = 0 → t * (W x : ℚ) = 0 ∧ ∀ i, cc i * (φ i x : ℚ) = 0 := by
    intro x hx hψx
    have h1 := hdec x
    rw [hψx, Int.cast_zero] at h1
    have hs : 0 ≤ ∑ i, cc i * (φ i x : ℚ) := Finset.sum_nonneg fun i _ => hnn i x hx
    have hW0 := hnW x hx
    have hs0 : ∑ i, cc i * (φ i x : ℚ) = 0 := by linarith
    exact ⟨by linarith, fun i => (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnn i x hx)).mp hs0 i
      (Finset.mem_univ i)⟩
  have hK' : ∀ b, ψ b = 0 → t * (W b : ℚ) = 0 ∧ ∀ i, cc i * (φ i b : ℚ) = 0 := by
    intro b hb
    obtain ⟨p, hp, q, hq, hp0, hq0, rfl⟩ := hker b hb
    obtain ⟨h1, h2⟩ := hK p hp hp0
    obtain ⟨h3, h4⟩ := hK q hq hq0
    refine ⟨by rw [map_sub]; push_cast; linarith, fun i => ?_⟩
    rw [map_sub]; push_cast; linarith [h2 i, h4 i]
  have hprop : ∀ x, t * (W x : ℚ) = ψ x * (t * W a₁) ∧ ∀ i, cc i * (φ i x : ℚ) = ψ x * (cc i * φ i a₁) := by
    intro x
    obtain ⟨h1, h2⟩ := hK' (x - ψ x • a₁) (by rw [map_sub, map_zsmul, ha₁, smul_eq_mul, mul_one, sub_self])
    refine ⟨?_, fun i => ?_⟩
    · rw [map_sub, map_zsmul, smul_eq_mul] at h1; push_cast at h1; linarith
    · have := h2 i; rw [map_sub, map_zsmul, smul_eq_mul] at this; push_cast at this; linarith
  by_cases htz : t = 0
  · right
    have h1 := hdec a₁
    rw [ha₁, htz, zero_mul, zero_add, Int.cast_one] at h1
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1 ▸ one_ne_zero : ∑ i, cc i * (φ i a₁ : ℚ) ≠ 0)
    have hci : cc i ≠ 0 := fun h0 => hi (by rw [h0, zero_mul])
    have hij := hφj0 i hci
    have hlin : ∀ x, φ i x = ψ x * φ i a₁ := by
      intro x
      have := (hprop x).2 i
      have : (φ i x : ℚ) = ψ x * φ i a₁ := by
        apply mul_left_cancel₀ hci; rw [this]; ring
      exact_mod_cast this
    obtain ⟨bi, hbiQ, hbi⟩ := (hfac i).2.1
    have hm := eq_one_of_mul_eq_one_of_nonneg (h.functional_nonneg_of_mem_saturationAddDifferences hij ha₁M) (by rw [← hlin, hbi])
    refine ⟨i, hij, AddMonoidHom.ext fun x => ?_⟩
    rw [hlin x, hm, mul_one]
  · left
    have hlin : ∀ x, W x = ψ x * W a₁ := by
      intro x
      have := (hprop x).1
      have : (W x : ℚ) = ψ x * W a₁ := by
        apply mul_left_cancel₀ htz; rw [this]; ring
      exact_mod_cast this
    have hc0 : (0 : ℤ) < c := by exact_mod_cast hc
    have hm0 : 0 ≤ ψ₀ a₁ := by
      have := h.weight_nonneg_of_mem_saturationAddDifferences hWj ha₁M
      rw [← hψ] at this; exact (mul_nonneg_iff_of_pos_left hc0).mp this
    have hlin0 : ∀ x, ψ₀ x = ψ x * ψ₀ a₁ := by
      intro x
      apply mul_left_cancel₀ hc0.ne'
      rw [hψ, hlin, ← hψ]; ring
    have hm := eq_one_of_mul_eq_one_of_nonneg hm0 (by rw [← hlin0, hx₀])
    exact AddMonoidHom.ext fun x => by rw [hlin0 x, hm, mul_one]

end Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.WeightedVertices
