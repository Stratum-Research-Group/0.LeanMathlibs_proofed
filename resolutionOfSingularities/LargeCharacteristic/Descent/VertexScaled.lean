import LargeCharacteristic.Descent.VertexParts

noncomputable section

namespace LargeCharacteristic

namespace Descent

variable {κ : Type*} [Field κ] {e f : ℕ} (n : Fin e → ℕ) (N : ℕ) {ι : Type*}

theorem vertex_scaled_exists (hN : 0 < N)
    (F₀ : MonicSystem (MvPowerSeries (Fin e ⊕ Fin f) κ) ι)
    (hF₀ : F₀.Admissible 0 (Centre.standard (vertexWeightZero n N) (vertexWeightZero_nonneg n N))) :
    ∃ F : MonicSystem (MvPowerSeries (Option (Fin e ⊕ Fin f)) κ) ι, F.deg = F₀.deg ∧
      ∀ i, ∀ l ≤ F₀.deg,
        MvPowerSeries.subst (weightedReesSubstVars κ (Fin f) n) ((F₀.f i).coeff l) =
          MvPowerSeries.X none ^ (N * (F₀.deg - l)) * (F.f i).coeff l := by
  classical
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hw0 : ∀ c : Fin e ⊕ Fin f →₀ ℕ,
      exponentWeight (vertexWeightZero n N) c = (weightedReesWt n c : ℝ) / N := by
    intro c
    unfold exponentWeight weightedReesWt
    rw [Finsupp.sum_fintype _ _ (fun _ => zero_mul _), Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rcases x with j | t
    · simp [vertexWeightZero, mul_div_assoc]
    · simp [vertexWeightZero]

  have hwt : ∀ i, ∀ l ≤ F₀.deg, ∀ c : Fin e ⊕ Fin f →₀ ℕ,
      MvPowerSeries.coeff c ((F₀.f i).coeff l) ≠ 0 → N * (F₀.deg - l) ≤ weightedReesWt n c := by
    intro i l hl c hc
    rcases eq_or_lt_of_le hl with rfl | hlt
    · simp
    · have h0 := hF₀.2 i (F₀.deg - l) (by omega) (Nat.sub_le _ _)
      simp only [Pi.zero_apply, Polynomial.taylor_zero, Nat.sub_sub_self hl] at h0
      have h1 : ((F₀.deg - l : ℕ) : ℝ) ≤ exponentWeight (vertexWeightZero n N) c :=
        ((Centre.standard (vertexWeightZero n N) (vertexWeightZero_nonneg n N)).mem_ideal_iff
        (φ := AlgEquiv.refl) (fun _ => rfl) _ _).mp h0 c hc
      rw [hw0, le_div_iff₀ hNpos] at h1
      have h2 : (F₀.deg - l) * N ≤ weightedReesWt n c := by exact_mod_cast h1
      rw [mul_comm]
      exact h2

  let G : ι → ℕ → MvPowerSeries (Option (Fin e ⊕ Fin f)) κ := fun i l β =>
    if β none + N * (F₀.deg - l) = weightedReesWt n (Finsupp.some β) then
      MvPowerSeries.coeff (Finsupp.some β) ((F₀.f i).coeff l) else 0
  have hGc : ∀ i l (c : Fin e ⊕ Fin f →₀ ℕ) (t : ℕ),
      MvPowerSeries.coeff (c.optionElim t) (G i l) =
        if t + N * (F₀.deg - l) = weightedReesWt n c then
          MvPowerSeries.coeff c ((F₀.f i).coeff l) else 0 := by
    intro i l c t
    rw [MvPowerSeries.coeff_apply]
    simp only [G, Finsupp.optionElim_apply_none, Finsupp.some_optionElim]
  have hG : ∀ i, ∀ l ≤ F₀.deg,
      MvPowerSeries.subst (weightedReesSubstVars κ (Fin f) n) ((F₀.f i).coeff l) =
        MvPowerSeries.X none ^ (N * (F₀.deg - l)) * G i l := by
    intro i l hl
    ext β
    obtain ⟨c, t, rfl⟩ : ∃ (c : Fin e ⊕ Fin f →₀ ℕ) (t : ℕ), β = c.optionElim t :=
      ⟨Finsupp.some β, β none, by ext o; cases o <;> simp⟩
    rw [weightedRees_coeff_subst, MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial_mul,
      one_mul]
    by_cases ht : N * (F₀.deg - l) ≤ t
    · have hsplit : c.optionElim t - Finsupp.single none (N * (F₀.deg - l)) =
          c.optionElim (t - N * (F₀.deg - l)) := by
        ext o
        cases o <;> simp
      have hle : Finsupp.single none (N * (F₀.deg - l)) ≤ c.optionElim t := by
        rw [Finsupp.single_le_iff]; simpa using ht
      rw [if_pos hle, hsplit, hGc,
        Nat.sub_add_cancel ht]
    · have hle : ¬ Finsupp.single none (N * (F₀.deg - l)) ≤ c.optionElim t := by
        rw [Finsupp.single_le_iff]; simpa using ht
      rw [if_neg hle]
      split_ifs with h
      · by_contra hc
        exact ht (by rw [h]; exact hwt i l hl c hc)
      · rfl

  let P : ι → Polynomial (MvPowerSeries (Option (Fin e ⊕ Fin f)) κ) := fun i =>
    Polynomial.X ^ F₀.deg + ∑ l ∈ Finset.range F₀.deg, Polynomial.C (G i l) * Polynomial.X ^ l
  have hlow : ∀ i, Polynomial.degree
      (∑ l ∈ Finset.range F₀.deg, Polynomial.C (G i l) * Polynomial.X ^ l) < (F₀.deg : WithBot ℕ) := by
    intro i
    rw [← Polynomial.mem_degreeLT]
    refine Submodule.sum_mem _ fun l hl => ?_
    rw [Polynomial.mem_degreeLT]
    exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _)
      (by exact_mod_cast Finset.mem_range.mp hl)
  have hmonic : ∀ i, (P i).Monic := fun i => Polynomial.monic_X_pow_add (hlow i)
  have hnat : ∀ i, (P i).natDegree = F₀.deg := by
    intro i
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt
      (by rw [Polynomial.degree_X_pow]; exact hlow i), Polynomial.natDegree_X_pow]
  have hcoeff : ∀ i, ∀ l < F₀.deg, (P i).coeff l = G i l := by
    intro i l hl
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul_X_pow, if_neg hl.ne, zero_add]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr hl)]
  refine ⟨MonicSystem.mk F₀.deg P hmonic hnat F₀.deg_pos, rfl, fun i l hl => ?_⟩
  show _ = _ * (P i).coeff l
  rcases eq_or_lt_of_le hl with rfl | hlt
  · have h1 : (F₀.f i).coeff F₀.deg = 1 := by
      have := (F₀.monic i).coeff_natDegree
      rwa [F₀.natDegree_eq i] at this
    have h2 : (P i).coeff F₀.deg = 1 := by
      have := (hmonic i).coeff_natDegree
      rwa [hnat i] at this
    rw [h1, h2, Nat.sub_self, mul_zero, pow_zero, mul_one,
      ← MvPowerSeries.coe_substAlgHom weightedReesSubstVars_hasSubst, map_one]
  · rw [hcoeff i l hlt]
    exact hG i l hl

end Descent

end LargeCharacteristic

end
