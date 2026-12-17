import Desingularization.SemistableReduction.ImmediateRadicialExtensions.DifferentialCorrectionVanishing
open scoped NNReal
open PowerSeries Filter Topology

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.NewtonMaps

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0}

theorem exists_ne_zero_eq_div (A : Subalgebra k K) (hfrac : ∀ g : K, ∃ a ∈ A, ∃ h ∈ A, g = a / h) (g : K) :
    ∃ a ∈ A, ∃ h ∈ A, h ≠ 0 ∧ g = a / h := by
  obtain ⟨a, ha, h, hh, rfl⟩ := hfrac g
  by_cases h0 : h = 0
  · exact ⟨0, A.zero_mem, 1, A.one_mem, one_ne_zero, by simp [h0]⟩
  · exact ⟨a, ha, h, hh, h0, rfl⟩

theorem weightedCoeffTendstoZero_of_forall_eq_div (θ : K →ₐ[k] PowerSeries K) (hc : ∀ g, coeff 0 (θ g) = g) (A : Subalgebra k K)
    (hfrac : ∀ g : K, ∃ a ∈ A, ∃ h ∈ A, g = a / h) {Λ Λ' : ℝ≥0} (hΛ : Λ < Λ')
    (hinZ : ∀ g, g ≠ 0 → ∀ m, 0 < m → v (coeff m (θ g)) * Λ ^ m < v g)
    (hover : ∀ g ∈ A, ∃ C : ℝ≥0, ∀ l m, v (coeff m (θ (coeff l (θ g)))) * Λ' ^ (m + l) ≤ C)
    (g : K) : WeightedCoeffTendstoZero v Λ (θ g) := by
  obtain ⟨a, ha, h, hh, h0, rfl⟩ := exists_ne_zero_eq_div A hfrac g
  exact weightedCoeffTendstoZero_div θ hc (weightedCoeffTendstoZero_of_iterate_bounded θ hc hΛ (hover a ha)) (constantCoeffStrictlyDominates_of_ne_zero θ hc hinZ h0)
    (weightedCoeffTendstoZero_of_iterate_bounded θ hc hΛ (hover h hh))

theorem eventually_constantCoeffStrictlyDominates (θ : K →ₐ[k] PowerSeries K) (hc : ∀ g, coeff 0 (θ g) = g) (A : Subalgebra k K)
    {Λ Λ' : ℝ≥0} (hΛ : Λ < Λ')
    (hinZ : ∀ g, g ≠ 0 → ∀ m, 0 < m → v (coeff m (θ g)) * Λ ^ m < v g)
    (hover : ∀ g ∈ A, ∃ C : ℝ≥0, ∀ l m, v (coeff m (θ (coeff l (θ g)))) * Λ' ^ (m + l) ≤ C)
    {a : K} (ha : a ∈ A) (ha0 : a ≠ 0) : ∀ᶠ r in 𝓝 Λ, ConstantCoeffStrictlyDominates v r (θ a) := by
  obtain ⟨C, hC⟩ := hover a ha
  exact eventually_constantCoeffStrictlyDominates_nhds hΛ (constantCoeffStrictlyDominates_of_ne_zero θ hc hinZ ha0)
    (fun m => by have := hC 0 m; rwa [hc, add_zero] at this)

theorem constantCoeffStrictlyDominates_of_le {ρ ρ₀ : ℝ≥0} (h : ρ ≤ ρ₀) {f : PowerSeries K} (hf : ConstantCoeffStrictlyDominates v ρ₀ f) :
    ConstantCoeffStrictlyDominates v ρ f :=
  ⟨hf.1, fun m hm => by rw [weightedCoeff_zero]; exact (weightedCoeff_mono h f m).trans_lt (by rw [← weightedCoeff_zero ρ₀]; exact hf.2 m hm)⟩

theorem exists_gt_forall_Ioo_of_eventually {Λ : ℝ≥0} {P : ℝ≥0 → Prop} (h : ∀ᶠ r in 𝓝 Λ, P r) :
    ∃ b, Λ < b ∧ ∀ r, Λ < r → r < b → P r := by
  have h' : ∀ᶠ r in 𝓝[>] Λ, P r := nhdsWithin_le_nhds h
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h'
  exact ⟨u, hu, fun r hr1 hr2 => hsub ⟨hr1, hr2⟩⟩

theorem exists_one_lt_pow_mul_le_one {c0' : ℝ≥0} (h : c0' < 1) (M : ℕ) : ∃ c : ℝ≥0, 1 < c ∧ c ^ M * c0' ≤ 1 := by
  have ht : Tendsto (fun t : ℝ≥0 => t ^ M * c0') (𝓝 1) (𝓝 (1 ^ M * c0')) :=
    ((continuous_pow M).mul continuous_const).tendsto 1
  rw [one_pow, one_mul] at ht
  obtain ⟨b, hb, hP⟩ := exists_gt_forall_Ioo_of_eventually (ht.eventually_lt_const h)
  obtain ⟨c, hc1, hc2⟩ := exists_between hb
  exact ⟨c, hc1, (hP c hc1 hc2).le⟩

theorem weightedCoeff_le_of_constantCoeffStrictlyDominates {ρ : ℝ≥0} {f : PowerSeries K} (hf : ConstantCoeffStrictlyDominates v ρ f) (m : ℕ) :
    weightedCoeff v ρ f m ≤ v (coeff 0 f) := by
  rcases Nat.eq_zero_or_pos m with h | h
  · rw [h, weightedCoeff_zero]
  · rw [← weightedCoeff_zero ρ f]; exact (hf.2 m h).le

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0}

theorem le_trdeg_of_algebraicIndependent [Algebra.EssFiniteType k K] {n : ℕ} {τ : Fin n → K}
    (hτ : AlgebraicIndependent k τ) : n ≤ (Algebra.trdeg k K).toNat := by
  have h1 := hτ.lift_cardinalMk_le_trdeg
  simp only [Cardinal.mk_fintype, Fintype.card_fin, Cardinal.lift_natCast, Cardinal.lift_id'] at h1
  have h2 : Algebra.trdeg k K < Cardinal.aleph0 := trdeg_lt_aleph0 k K
  have h1' : (n : Cardinal) ≤ Algebra.trdeg k K := by simpa using h1
  have := Cardinal.toNat_le_toNat h1' h2
  simpa using this

theorem sq_mul_lt_one_of_pow_mul_le_one {c c0 c0' : ℝ≥0} {n N : ℕ} (hc1 : 1 < c) (hnN : n ≤ N) (hc0 : c0 < c0')
    (h : c ^ (4 * N + 4) * c0' ≤ 1) :
    c ^ 2 * c0 < 1 ∧ c ^ 2 * (max (c ^ 2) 1 ^ n * c0') < 1 ∧
      max (c ^ 2) 1 ^ n * (c ^ 2 * (max (c ^ 2) 1 ^ n * c0')) ^ 2 ≤ max (c ^ 2) 1 ^ n * c0' := by
  have hc1' : 1 ≤ c := hc1.le
  have hm : max (c ^ 2) 1 = c ^ 2 := max_eq_left (one_le_pow₀ hc1')
  rw [hm]
  have hpos : 0 < c0' := lt_of_le_of_lt zero_le hc0
  have hmono : ∀ a b : ℕ, a ≤ b → c ^ a ≤ c ^ b := fun a b hab => pow_le_pow_right₀ hc1' hab
  refine ⟨?_, ?_, ?_⟩
  · calc c ^ 2 * c0 < c ^ 2 * c0' := mul_lt_mul_of_pos_left hc0 (by positivity)
      _ ≤ c ^ (4 * N + 4) * c0' := mul_le_mul_of_nonneg_right (hmono _ _ (by omega)) zero_le
      _ ≤ 1 := h
  · calc c ^ 2 * ((c ^ 2) ^ n * c0') = c ^ (2 * n + 2) * c0' := by ring
      _ < c ^ (4 * N + 4) * c0' :=
          mul_lt_mul_of_pos_right (pow_lt_pow_right₀ hc1 (by omega)) hpos
      _ ≤ 1 := h
  · have e : (c ^ 2) ^ n * (c ^ 2 * ((c ^ 2) ^ n * c0')) ^ 2 =
        ((c ^ 2) ^ n * c0') * (c ^ (4 * n + 4) * c0') := by ring
    rw [e]
    refine mul_le_of_le_one_right zero_le ?_
    exact le_trans (mul_le_mul_of_nonneg_right (hmono _ _ (by omega)) zero_le) h

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {v : Valuation K ℝ≥0} {n : ℕ}
  {T : K →ₐ[k] MvPowerSeries (Fin n) K}

theorem coeff_zero_det_normalizedJacobian (θ : K →ₐ[k] PowerSeries K) (hc : ∀ g, coeff 0 (θ g) = g) {τ : Fin n → K}
    (hτ0 : ∀ i, τ i ≠ 0) (hτ : ∀ i, T (τ i) = MvPowerSeries.C (τ i) + MvPowerSeries.X i) :
    coeff 0 (normalizedJacobian T θ τ).det = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply, RingHom.map_det]
  have : (constantCoeff : PowerSeries K →+* K).mapMatrix (normalizedJacobian T θ τ) = 1 := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, normalizedJacobian, map_mul, constantCoeff_C,
      Matrix.one_apply]
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_coeffwiseDerivative, hc, taylorPartialDeriv_basis_eq_ite hτ]
    split_ifs with h
    · subst h; rw [div_self (hτ0 i), mul_one]
    · rw [mul_zero]
  rw [this, Matrix.det_one]

theorem weightedCoeffBounded_normalizedJacobian {τ : Fin n → K} (hτ0 : ∀ i, τ i ≠ 0) {c : ℝ≥0}
    (hT1 : ∀ j x, v (taylorPartialDeriv T j x) * v (τ j) ≤ c ^ 2 * v x) (θ : K →ₐ[k] PowerSeries K) {r : ℝ≥0}
    (B : Fin n → ℝ≥0) (hτs : ∀ i m, weightedCoeff v r (θ (τ i)) m ≤ B i) (i j : Fin n) :
    WeightedCoeffBounded v r (normalizedJacobian T θ τ i j) (c ^ 2 * B i / v (τ i)) := by
  have hvτ : ∀ i, 0 < v (τ i) := fun i => pos_iff_ne_zero.2 ((v.ne_zero_iff).2 (hτ0 i))
  intro m
  simp only [normalizedJacobian]
  rw [weightedCoeff_C_mul, map_div₀]
  calc v (τ j) / v (τ i) * weightedCoeff v r (coeffwiseDerivative T j (θ (τ i))) m
      ≤ v (τ j) / v (τ i) * (c ^ 2 / v (τ j) * B i) :=
        mul_le_mul_of_nonneg_left ((weightedCoeff_coeffwiseDerivative_le hτ0 hT1 r j _ m).trans
          (mul_le_mul_of_nonneg_left (hτs i m) zero_le)) zero_le
    _ = c ^ 2 * B i / v (τ i) := by field_simp [(hvτ j).ne', (hvτ i).ne']

theorem exists_inverse_normalizedJacobian_weightedCoeff_le (θ : K →ₐ[k] PowerSeries K) {τ : Fin n → K} {r B : ℝ≥0} (hB : 1 ≤ B)
    (hdet : ConstantCoeffStrictlyDominates v r (normalizedJacobian T θ τ).det) (h0 : coeff 0 (normalizedJacobian T θ τ).det = 1)
    (hb : ∀ i j, WeightedCoeffBounded v r (normalizedJacobian T θ τ i j) B) :
    ∃ Jinv : Matrix (Fin n) (Fin n) (PowerSeries K), normalizedJacobian T θ τ * Jinv = 1 ∧
      ∀ i j m, weightedCoeff v r (Jinv i j) m ≤ B ^ n := by
  set J := normalizedJacobian T θ τ
  refine ⟨J.det⁻¹ • J.adjugate, ?_, fun i j m => ?_⟩
  · rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, PowerSeries.inv_mul_cancel, one_smul]
    rw [← coeff_zero_eq_constantCoeff_apply, h0]; exact one_ne_zero
  · rw [Matrix.smul_apply, smul_eq_mul]
    have hinv : WeightedCoeffBounded v r J.det⁻¹ 1 := by
      intro m
      have h1 : (v (coeff 0 J.det))⁻¹ = 1 := by rw [h0, map_one, inv_one]
      rcases Nat.eq_zero_or_pos m with hm | hm
      · rw [hm, weightedCoeff_inv_zero, h1]
      · exact ((constantCoeffStrictlyDominates_inv hdet).2 m hm).le.trans (by rw [weightedCoeff_inv_zero, h1])
    have := weightedCoeffBounded_mul hinv (weightedCoeffBounded_adjugate hB J hb i j) m
    rwa [one_mul] at this

end
end Desingularization.SemistableReduction.AlgClosedValuedFields.NewtonMaps
