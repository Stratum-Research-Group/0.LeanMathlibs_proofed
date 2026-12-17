import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CoeffsBounded
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct
open Desingularization.LogResolution.ExistenceOfResolution.GaussNormRoots Filter Topology

variable {Kf : Type*} [Field Kf] {v : AbsoluteValue Kf ℝ}

theorem exists_lt_pow_of_lt_one (k : ℕ) {a : ℝ} (ha : a < 1) : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ a < r ^ k := by
  have ht : Tendsto (fun r : ℝ => r ^ k) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
    have := ((continuous_pow k).tendsto (1 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
    simpa using this
  have h1 : ∀ᶠ r in 𝓝[<] (1 : ℝ), a < r ^ k := ht.eventually (lt_mem_nhds ha)
  have h2 : ∀ᶠ r in 𝓝[<] (1 : ℝ), 0 < r :=
    (nhdsWithin_le_nhds (s := Set.Iio 1)) (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have h3 : ∀ᶠ r in 𝓝[<] (1 : ℝ), r < 1 := self_mem_nhdsWithin
  obtain ⟨r, hr1, hr2, hr3⟩ := (h1.and (h2.and h3)).exists
  exact ⟨r, hr2, hr3, hr1⟩

theorem apply_coeff_le_of_eval_le (hna : IsNonarchimedean v)
    (hdense : ∀ r : ℝ, 0 < r → r < 1 → ∃ y : Kf, v y = r) (K : Polynomial Kf) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ y : Kf, v y < 1 → v (K.eval y) ≤ C) : ∀ k, v (K.coeff k) ≤ C := by
  classical
  by_contra hneg
  push Not at hneg
  obtain ⟨k1, hk1⟩ := hneg
  have hk1s : k1 ∈ K.support := by
    rw [Polynomial.mem_support_iff]; intro h0; rw [h0, map_zero] at hk1; linarith
  have hs : K.support.Nonempty := ⟨k1, hk1s⟩
  set M := K.support.sup' hs (fun k => v (K.coeff k)) with hMdef
  have hle : ∀ k, v (K.coeff k) ≤ M := by
    intro k
    by_cases hk : k ∈ K.support
    · exact Finset.le_sup' (fun k => v (K.coeff k)) hk
    · rw [Polynomial.notMem_support_iff.mp hk, map_zero]
      exact (v.nonneg _).trans (Finset.le_sup' (fun k => v (K.coeff k)) hk1s)
  have hCM : C < M := lt_of_lt_of_le hk1 (hle k1)
  have hM0 : 0 < M := lt_of_le_of_lt hC hCM
  obtain ⟨k2, hk2s, hk2M⟩ := Finset.exists_mem_eq_sup' hs (fun k => v (K.coeff k))
  set S := K.support.filter (fun k => v (K.coeff k) = M) with hSdef
  have hS : S.Nonempty := ⟨k2, Finset.mem_filter.mpr ⟨hk2s, hk2M.symm⟩⟩
  set k0 := S.min' hS with hk0def
  have hk0S : k0 ∈ S := S.min'_mem hS
  have hk0M : v (K.coeff k0) = M := (Finset.mem_filter.mp hk0S).2
  have hlt : ∀ k < k0, v (K.coeff k) < M := by
    intro k hk
    rcases lt_or_eq_of_le (hle k) with h' | h'
    · exact h'
    · exfalso
      by_cases hks : k ∈ K.support
      · have : k ∈ S := Finset.mem_filter.mpr ⟨hks, h'⟩
        have := S.min'_le k this
        omega
      · rw [Polynomial.notMem_support_iff.mp hks, map_zero] at h'; linarith
  set T : Finset ℝ := insert C ((Finset.range k0).image (fun k => v (K.coeff k))) with hTdef
  have hT : T.Nonempty := ⟨C, Finset.mem_insert_self _ _⟩
  set θ := T.max' hT
  have hθ : θ < M := by
    have hθT : θ ∈ T := T.max'_mem hT
    rcases Finset.mem_insert.mp hθT with h' | hx'
    · rw [h']; exact hCM
    · obtain ⟨k, hk, hk'⟩ := Finset.mem_image.mp hx'
      rw [← hk']; exact hlt k (Finset.mem_range.mp hk)
  have hCθ : C ≤ θ := T.le_max' C (Finset.mem_insert_self _ _)
  have hkθ : ∀ k < k0, v (K.coeff k) ≤ θ := fun k hk =>
    T.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩))
  obtain ⟨r, hr0, hr1, hrk⟩ := exists_lt_pow_of_lt_one k0 (a := θ / M) (by rw [div_lt_one hM0]; exact hθ)
  obtain ⟨y, hy⟩ := hdense r hr0 hr1
  have hThetaLt : θ < M * r ^ k0 := by
    have := (div_lt_iff₀ hM0).mp hrk; linarith
  have hterm : v (K.coeff k0 * y ^ k0) = M * r ^ k0 := by rw [map_mul, map_pow, hy, hk0M]
  have hrest : v (∑ k ∈ K.support.erase k0, K.coeff k * y ^ k) < M * r ^ k0 := by
    apply finset_sum_lt_of_forall_lt hna (by positivity)
    intro k hk
    have hkne : k ≠ k0 := Finset.ne_of_mem_erase hk
    rw [map_mul, map_pow, hy]
    rcases lt_or_gt_of_ne hkne with hk' | hk'
    · calc v (K.coeff k) * r ^ k ≤ θ * 1 := by
            gcongr
            · exact (v.nonneg _).trans (hkθ k hk')
            · exact hkθ k hk'
            · exact pow_le_one₀ hr0.le hr1.le
        _ < M * r ^ k0 := by linarith
    · calc v (K.coeff k) * r ^ k ≤ M * r ^ k := by gcongr; exact hle k
        _ < M * r ^ k0 := by
            apply mul_lt_mul_of_pos_left _ hM0
            exact pow_lt_pow_right_of_lt_one₀ hr0 hr1 hk'
  have heval : K.eval y = K.coeff k0 * y ^ k0 + ∑ k ∈ K.support.erase k0, K.coeff k * y ^ k := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def,
      ← Finset.add_sum_erase _ _ (Finset.mem_filter.mp hk0S).1]
  have hv : v (K.eval y) = M * r ^ k0 := by
    rw [heval, norm_add_eq_left_of_lt hna (by rw [hterm]; exact hrest), hterm]
  have := h y (by rw [hy]; exact hr1)
  linarith

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct
