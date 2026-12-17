import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.LinearTermExtension
open scoped NNReal

namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.OverconvergentPolynomials

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}

noncomputable def evaluationMap (θ : K →ₐ[k] PowerSeries K) : K →+* MvPowerSeries (Option Unit) K :=
  (MvPowerSeries.optionEquivLeft Unit K).symm.toRingEquiv.toRingHom.comp
    ((PowerSeries.map θ.toRingHom).comp θ.toRingHom)

lemma coeff_phi (θ : K →ₐ[k] PowerSeries K) (g : K) (n : Option Unit →₀ ℕ) :
    MvPowerSeries.coeff n (evaluationMap θ g) = coeffMap θ (n (some ())) (coeffMap θ (n none) g) := by
  have e := Finsupp.optionElim_some n
  conv_lhs => rw [← e]
  rw [← MvPowerSeries.coeff_coeff_optionEquivLeft]
  have : MvPowerSeries.optionEquivLeft Unit K (evaluationMap θ g) = PowerSeries.map θ.toRingHom (θ g) := by
    simp [evaluationMap]
  rw [this, PowerSeries.coeff_map]
  have h2 := coeff_psi θ (coeffMap θ (n none) g) n.some
  rw [Finsupp.some_apply] at h2
  exact h2

lemma degree_eq_coe (n : Option Unit →₀ ℕ) : n.degree = n none + n (some ()) := by
  rw [Finsupp.degree_eq_sum, Fintype.sum_option]; simp

lemma coeff_zero_eq_zero (θ : K →ₐ[k] PowerSeries K) (m : ℕ) : coeffMap θ m 0 = 0 := by simp [coeffMap]

lemma succ_le (θ : K →ₐ[k] PowerSeries K) {Λ : ℝ≥0} (hF : IsFamily v θ Λ) (h : K) (m : ℕ) :
    v (coeffMap θ m h) * Λ ^ m ≤ v h := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [hF.const]
  · by_cases h0 : h = 0
    · subst h0; simp [coeff_zero_eq_zero]
    · exact (hF.coeff_mul_pow_degree_lt h h0 m hm).le

lemma phi_satisfies (θ : K →ₐ[k] PowerSeries K) {Λ : ℝ≥0} (hF : IsFamily v θ Λ)
    (hconv : ∀ g, Filter.Tendsto (fun m => v (coeffMap θ m g) * Λ ^ m) Filter.atTop (nhds 0)) :
    AdmissibleData (k := k) v (evaluationMap θ) Λ where
  pos := hF.pos
  const g := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_phi]; simp [hF.const]
  coeff_mul_pow_degree_lt g hg n hn := by
    rw [coeff_phi, degree_eq_coe]
    set l := n none
    set m := n (some ())
    have hΛ := hF.pos
    rcases Nat.eq_zero_or_pos l with hl | hl
    · have hm : 0 < m := by
        rw [Nat.pos_iff_ne_zero]; intro hm; apply hn; ext a
        rcases a with _ | ⟨⟩
        · simpa using hl
        · simpa using hm
      rw [hl, hF.const, zero_add]; exact hF.coeff_mul_pow_degree_lt g hg m hm
    · by_cases h0 : coeffMap θ l g = 0
      · rw [h0, coeff_zero_eq_zero]; simpa [pos_iff_ne_zero] using hg
      rw [pow_add, mul_comm (Λ ^ l), ← mul_assoc]
      calc v (coeffMap θ m (coeffMap θ l g)) * Λ ^ m * Λ ^ l ≤ v (coeffMap θ l g) * Λ ^ l := by
            gcongr; exact succ_le θ hF _ m
        _ < v g := hF.coeff_mul_pow_degree_lt g hg l hl
  tail g ε hε := by
    classical
    have hΛ := hF.pos
    obtain ⟨L0, hL0⟩ := Filter.eventually_atTop.1 ((hconv g).eventually (ge_mem_nhds hε))
    have hM : ∀ l, ∃ M, ∀ m, M ≤ m → v (coeffMap θ m (coeffMap θ l g)) * Λ ^ m ≤ ε / Λ ^ l := fun l =>
      Filter.eventually_atTop.1 ((hconv (coeffMap θ l g)).eventually (ge_mem_nhds (by positivity)))
    choose M hM using hM
    refine ⟨L0 + (Finset.range L0).sup M, fun n hn => ?_⟩
    rw [coeff_phi, degree_eq_coe]
    rw [degree_eq_coe] at hn
    set l := n none
    set m := n (some ())
    rw [pow_add, mul_comm (Λ ^ l), ← mul_assoc]
    by_cases hl : L0 ≤ l
    · calc v (coeffMap θ m (coeffMap θ l g)) * Λ ^ m * Λ ^ l ≤ v (coeffMap θ l g) * Λ ^ l := by
            gcongr; exact succ_le θ hF _ m
        _ ≤ ε := hL0 l hl
    · have h1 : M l ≤ m := by
        have := Finset.le_sup (f := M) (Finset.mem_range.2 (not_le.1 hl)); omega
      have h2 := hM l m h1
      rw [le_div_iff₀ (by positivity)] at h2
      exact h2
  alg c n hn := by
    rw [coeff_phi]
    have h1 := (psi_satisfies θ hF hconv).alg c
    by_cases hl : n none = 0
    · rw [hl]
      have hm : n (some ()) ≠ 0 := by
        intro hm; apply hn; ext a
        rcases a with _ | ⟨⟩
        · simpa using hl
        · simpa using hm
      rw [hF.const]
      have := h1 (Finsupp.single () (n (some ()))) (by simpa using hm)
      rwa [coeff_psi, Finsupp.single_eq_same] at this
    · have := h1 (Finsupp.single () (n none)) (by simpa using hl)
      rw [coeff_psi, Finsupp.single_eq_same] at this
      rw [this, coeff_zero_eq_zero]

theorem extension_evaluationMap (θ : K →ₐ[k] PowerSeries K) {Λ : ℝ≥0} (hF : IsFamily v θ Λ)
    (hconv : ∀ g, Filter.Tendsto (fun m => v (coeffMap θ m g) * Λ ^ m) Filter.atTop (nhds 0))
    {n : ℕ} (τ : Fin n → K) (hsep : IsSeparatingBasis k τ) (hpol : ∀ i, ∃ N, ∀ m, N < m → coeffMap θ m (τ i) = 0)
    (g : K) : Extension v (evaluationMap θ) Λ g := by
  classical
  refine extension_of_isSeparatingBasis (evaluationMap θ) (phi_satisfies θ hF hconv) τ hsep (fun i => ?_) g
  obtain ⟨N, hN⟩ := hpol i
  obtain ⟨ρ, hρ, C, hC⟩ := isIntegral_finset_sum (Finset.range (N + 1)) (fun l => coeffMap θ l (τ i))
    (fun l _ => extension_linearTerm θ hF hconv τ hsep hpol _)
  refine ⟨ρ, hρ, C * (max 1 ρ) ^ N, fun n => ?_⟩
  rw [coeff_phi, degree_eq_coe]
  by_cases hl : N < n none
  · rw [hN _ hl, coeff_zero_eq_zero]; simp
  · have h1 := hC (n none) (Finset.mem_range.2 (by omega)) (Finsupp.single () (n (some ())))
    rw [coeff_psi, degree_of_isUnit, Finsupp.single_eq_same] at h1
    rw [pow_add, mul_comm (ρ ^ _), ← mul_assoc]
    refine mul_le_mul' h1 ?_
    calc ρ ^ n none ≤ (max 1 ρ) ^ n none := pow_le_pow_left₀ zero_le (le_max_right _ _) _
      _ ≤ (max 1 ρ) ^ N := pow_le_pow_right₀ (le_max_left _ _) (by omega)

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.OverconvergentPolynomials
