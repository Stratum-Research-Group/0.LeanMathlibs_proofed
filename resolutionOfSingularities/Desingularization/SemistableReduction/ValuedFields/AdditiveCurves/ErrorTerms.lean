import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.NewtonIteration
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NewtonIteration

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ} {v : Valuation K ℝ≥0}

theorem coeff_sigma (f : PowerSeries K) (e : Option Unit →₀ ℕ) :
    coeff e (signatureSet f) = ((e none + e (some ())).choose (e none) : K) *
      PowerSeries.coeff (e none + e (some ())) f := by
  classical
  set N := e none + e (some ())
  rw [signatureSet, coeff_subst hasSubst_substFamily, finsum_eq_single _ (Finsupp.single () N)]
  · rw [Finsupp.prod_single_index (by simp), coeff_shift_pow, if_pos rfl, smul_eq_mul, coeff_unit]
    simp [mul_comm, N]
  · intro D hD
    have hD' : D = Finsupp.single () (D ()) := by ext; simp
    rw [hD', Finsupp.prod_single_index (by simp), coeff_shift_pow, if_neg, smul_zero]
    intro h; apply hD; rw [hD', ← h]

theorem theta_eq_sigma (θ : K →ₐ[k] PowerSeries K) (T : K →ₐ[k] MvPowerSeries (Fin n) K)
    (hTc : ∀ x, constantCoeff (T x) = x) (g : K) :
    psiRingHom θ T (fun _ => 0) g = signatureSet (θ g) := by
  ext e; rw [coeff_theta θ T hTc, coeff_sigma]

theorem errorTerm_quotient (Φ Θ : K →+* MvPowerSeries (Option Unit) K) {ρ c0' : ℝ≥0} (hc : c0' ≤ 1)
    {τ a h : K} (hτah : τ * h = a) (hh : h ≠ 0)
    (hΦc : ∀ g, constantCoeff (Φ g) = g) (hΘc : ∀ g, constantCoeff (Θ g) = g)
    (hΘτ : ∀ d, boundMonomial v (fun _ => ρ) (Θ τ) (v τ) d)
    (hΘinv : ∃ u, Θ h * u = 1 ∧ ∀ d, boundMonomial v (fun _ => ρ) u (v h)⁻¹ d)
    (hEa : ∀ d, boundMonomial v (fun _ => ρ) (Φ a - Θ a) (c0' * v a) d)
    (hEh : ∀ d, boundMonomial v (fun _ => ρ) (Φ h - Θ h) (c0' * v h) d) :
    ∀ d, boundMonomial v (fun _ => ρ) (Φ τ - Θ τ) (c0' * v τ) d := by
  obtain ⟨u, hu, hub⟩ := hΘinv
  have hvh : 0 < v h := pos_iff_ne_zero.2 ((v.ne_zero_iff).2 hh)
  set Eτ := Φ τ - Θ τ
  set Eh := Φ h - Θ h
  have hEh0 : order 1 Eh := order_constant_eq_zero (by simp [Eh, hΦc, hΘc])
  have hEτ0 : constantCoeff Eτ = 0 := by simp [Eτ, hΦc, hΘc]
  have key : Eτ = u * ((Φ a - Θ a) - Θ τ * Eh - Eh * Eτ) := by
    have h1 : Φ a - Θ a = Φ τ * Φ h - Θ τ * Θ h := by rw [← hτah, map_mul, map_mul]
    have h2 : Eτ * Θ h = (Φ a - Θ a) - Θ τ * Eh - Eh * Eτ := by rw [h1]; simp only [Eτ, Eh]; ring
    calc Eτ = Eτ * (Θ h * u) := by rw [hu, mul_one]
      _ = u * (Eτ * Θ h) := by ring
      _ = _ := by rw [h2]
  intro d
  induction d with
  | zero =>
    intro e he
    have he0 : e = 0 := (Finsupp.degree_eq_zero_iff e).1 (by omega)
    subst he0; simp [monomialWeight, hEτ0]
  | succ d ih =>
    rw [key]
    have hva : v a = v τ * v h := by rw [← hτah, map_mul]
    have b1 : boundMonomial v (fun _ => ρ) (Φ a - Θ a) (c0' * v τ * v h) (d + 1) := by
      have hx := hEa (d + 1); rwa [hva, ← mul_assoc] at hx
    have b2 : boundMonomial v (fun _ => ρ) (Θ τ * Eh) (c0' * v τ * v h) (d + 1) := by
      have hx := isMonomialBounded_mul (hΘτ (d + 1)) (hEh (d + 1))
      refine isMonomialBounded_mono hx (le_of_eq (by ring)) le_rfl
    have b3 : boundMonomial v (fun _ => ρ) (Eh * Eτ) (c0' * v τ * v h) (d + 1) := by
      have hx := isMonomialBounded_mul_order hEh0 (hEh (d + 1)) ih
      refine isMonomialBounded_mono hx ?_ le_rfl
      calc c0' * v h * (c0' * v τ) = c0' * (c0' * v τ * v h) := by ring
        _ ≤ 1 * (c0' * v τ * v h) := mul_le_mul_of_nonneg_right hc zero_le
        _ = c0' * v τ * v h := one_mul _
    have hx := isMonomialBounded_mul (hub (d + 1)) (isMonomialBounded_sub (isMonomialBounded_sub b1 b2) b3)
    refine isMonomialBounded_mono hx (le_of_eq ?_) le_rfl
    field_simp [hvh.ne']

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {n : ℕ} {v : Valuation K ℝ≥0}
open Filter Topology

theorem valuation_natCast_le_one (N : ℕ) : v (N : K) ≤ 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    push_cast
    exact (v.map_add _ _).trans (max_le ih (by simp))

theorem eventually_mem_subgroup (θ : K →ₐ[k] PowerSeries K) (hθc : ∀ g, PowerSeries.coeff 0 (θ g) = g)
    {Λ Λ' c0 c0' : ℝ≥0} (hΛ : Λ < Λ') (hΛ0 : 0 < Λ) (hc : c0 < c0')
    (hgrp : ∀ g l m, v (PowerSeries.coeff m (θ (PowerSeries.coeff l (θ g))) -
      ((m + l).choose l : K) * PowerSeries.coeff (m + l) (θ g)) * Λ ^ (m + l) ≤ c0 * v g)
    (a : K) (ha : a ≠ 0) (C : ℝ≥0)
    (hover : ∀ l m, v (PowerSeries.coeff m (θ (PowerSeries.coeff l (θ a)))) * Λ' ^ (m + l) ≤ C) :
    ∀ᶠ ρ in 𝓝 Λ, ∀ l m, v (PowerSeries.coeff m (θ (PowerSeries.coeff l (θ a))) -
      ((m + l).choose l : K) * PowerSeries.coeff (m + l) (θ a)) * ρ ^ (m + l) ≤ c0' * v a := by
  have hva : 0 < v a := pos_iff_ne_zero.2 ((v.ne_zero_iff).2 ha)
  obtain ⟨Λ2, h1, h2⟩ := exists_between hΛ
  have hΛ' : 0 < Λ' := lt_trans hΛ0 hΛ
  set r := Λ2 / Λ'
  have hr : r < 1 := (div_lt_one hΛ').2 h2
  obtain ⟨N0, hN0⟩ := exists_pow_lt_of_lt_one
    (div_pos (mul_pos (lt_of_le_of_lt zero_le hc) hva) (by positivity : (0 : ℝ≥0) < C + 1)) hr
  have e1 : ∀ᶠ ρ in 𝓝 Λ, ρ < Λ2 := Iio_mem_nhds h1
  have e2 : ∀ᶠ ρ in 𝓝 Λ, ∀ N ∈ Finset.range N0, c0 * ρ ^ N < c0' * Λ ^ N := by
    refine (Filter.eventually_all_finset _).2 (fun N _ => ?_)
    have ht : Tendsto (fun ρ : ℝ≥0 => c0 * ρ ^ N) (𝓝 Λ) (𝓝 (c0 * Λ ^ N)) :=
      (continuous_const.mul (continuous_pow N)).tendsto Λ
    exact ht.eventually_lt_const (mul_lt_mul_of_pos_right hc (pow_pos hΛ0 N))
  filter_upwards [e1, e2] with ρ hρ1 hρ2 l m
  set D := v (PowerSeries.coeff m (θ (PowerSeries.coeff l (θ a))) -
      ((m + l).choose l : K) * PowerSeries.coeff (m + l) (θ a))
  by_cases hN : m + l < N0
  · have hg := hgrp a l m
    have hpos : 0 < Λ ^ (m + l) := pow_pos hΛ0 _
    have h3 := hρ2 (m + l) (Finset.mem_range.2 hN)
    rw [← mul_le_mul_iff_left₀ hpos]
    calc D * ρ ^ (m + l) * Λ ^ (m + l) = (D * Λ ^ (m + l)) * ρ ^ (m + l) := by ring
      _ ≤ (c0 * v a) * ρ ^ (m + l) := mul_le_mul_of_nonneg_right hg zero_le
      _ = v a * (c0 * ρ ^ (m + l)) := by ring
      _ ≤ v a * (c0' * Λ ^ (m + l)) := mul_le_mul_of_nonneg_left h3.le zero_le
      _ = c0' * v a * Λ ^ (m + l) := by ring
  · push Not at hN
    have hD : D * Λ' ^ (m + l) ≤ C := by
      have hb1 := hover l m
      have hb2 : v (PowerSeries.coeff (m + l) (θ a)) * Λ' ^ (m + l) ≤ C := by
        have hx := hover 0 (m + l); rwa [hθc, add_zero] at hx
      calc D * Λ' ^ (m + l) ≤ max (v (PowerSeries.coeff m (θ (PowerSeries.coeff l (θ a)))))
            (v (((m + l).choose l : K) * PowerSeries.coeff (m + l) (θ a))) * Λ' ^ (m + l) :=
            mul_le_mul_of_nonneg_right (v.map_sub _ _) zero_le
        _ ≤ C := by
          rw [max_mul_of_nonneg _ _ zero_le]
          refine max_le hb1 (le_trans ?_ hb2)
          rw [map_mul]
          refine mul_le_mul_of_nonneg_right (mul_le_of_le_one_left zero_le ?_) zero_le
          exact valuation_natCast_le_one _
    have hρr : ρ ≤ Λ' * r := by simp only [r]; rw [mul_div_cancel₀ _ hΛ'.ne']; exact hρ1.le
    calc D * ρ ^ (m + l) ≤ D * (Λ' * r) ^ (m + l) := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ zero_le hρr _) zero_le
      _ = (D * Λ' ^ (m + l)) * r ^ (m + l) := by rw [mul_pow]; ring
      _ ≤ (C + 1) * r ^ N0 := mul_le_mul (hD.trans (le_add_of_nonneg_right zero_le))
          (pow_le_pow_of_le_one zero_le hr.le hN) zero_le zero_le
      _ ≤ (C + 1) * (c0' * v a / (C + 1)) := mul_le_mul_of_nonneg_left hN0.le zero_le
      _ = c0' * v a := mul_div_cancel₀ _ (by positivity)

theorem norm_errorTerm_le_of (θ : K →ₐ[k] PowerSeries K) (T : K →ₐ[k] MvPowerSeries (Fin n) K)
    (hTc : ∀ x, constantCoeff (T x) = x) {ρ B : ℝ≥0} (a : K)
    (h : ∀ l m, v (PowerSeries.coeff m (θ (PowerSeries.coeff l (θ a))) -
      ((m + l).choose l : K) * PowerSeries.coeff (m + l) (θ a)) * ρ ^ (m + l) ≤ B) (d : ℕ) :
    boundMonomial v (fun _ => ρ) (phiRingHom θ a - psiRingHom θ T (fun _ => 0) a) B d := by
  intro e _
  rw [monomialWeight, weightFunction_const, degree_eq_two, map_sub, coeff_phi, coeff_theta θ T hTc]
  have hx := h (e none) (e (some ()))
  rw [add_comm (e (some ())) (e none)] at hx
  exact hx

end
end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.NewtonIteration
