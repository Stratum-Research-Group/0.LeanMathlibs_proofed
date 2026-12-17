import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.ThetaApproximation
open scoped NNReal
open Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.Arcs

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

theorem summable_of_le_of_null [CompleteSpace P] {Λ : ℝ} {F : PowerSeries P} (hF : NullRelation Λ F)
    (f : ℕ → P) (hf : ∀ l, ‖f l‖ ≤ ‖PowerSeries.coeff l F‖ * Λ ^ l) : Summable f := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := hF (ε / 2) (half_pos hε)
  refine ⟨N, fun m hm => ?_⟩
  rw [dist_zero_right]
  exact ((hf m).trans (hN m hm)).trans_lt (half_lt_self hε)

theorem norm_add_four_le {a b c d : P} {B : ℝ} (ha : ‖a‖ ≤ B) (hb : ‖b‖ ≤ B) (hc : ‖c‖ ≤ B)
    (hd : ‖d‖ ≤ B) : ‖a + b + c + d‖ ≤ B := by
  have h := fun x y : P => IsUltrametricDist.norm_add_le_max x y
  exact (h _ _).trans (max_le ((h _ _).trans (max_le ((h _ _).trans (max_le ha hb)) hc)) hd)

end

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]
  {P : Type u} [NormedField P] [IsUltrametricDist P] [Algebra k P]
variable (v : Valuation K ℝ≥0) (η : K →ₐ[k] P) (φ : K →ₐ[k] PowerSeries P) (Λ : ℝ)
  (θ : K →ₐ[k] PowerSeries K) (c' : ℝ)

theorem norm_estimate [CompleteSpace P] (hη : ∀ g, ‖η g‖ = v g) (harc : IsArc η φ Λ) (hc0 : 0 ≤ c')
    (hc1 : c' ≤ 1)
    (hkey : ∀ g m, ‖η (coeffMap θ m g) - PowerSeries.coeff m (φ g)‖ * Λ ^ m ≤ c' * v g)
    (hnull : ∀ g, NullRelation Λ (PowerSeries.map (η : K →+* P) (θ g)))
    (b b'' : P) (hb : ‖b‖ ≤ Λ) (hb'' : ‖b''‖ ≤ Λ) (σ : P ≃ₐ[k] P) (hiso : ∀ x, ‖σ x‖ = ‖x‖)
    (hσ : ∀ h, σ (η h) = arcPoint φ b h) (cN : ℝ)
    (hD : IsDegreeLe (arcPoint φ (b + b'')) (fun h => σ (arcPoint φ (σ.symm b'') h)) cN) (h : K) :
    ‖(∑' l, eval (PowerSeries.map (η : K →+* P) (θ (coeffMap θ l h))) b * b'' ^ l) -
        eval (PowerSeries.map (η : K →+* P) (θ h)) (b + b'')‖ ≤ max c' (max cN 0) * v h := by
  have hΛ := harc.pos.le
  set χ : K → PowerSeries P := fun y => PowerSeries.map (η : K →+* P) (θ y) with hχ
  set B := max c' (max cN 0) * (v h : ℝ)
  have hvh : 0 ≤ (v h : ℝ) := by positivity
  have hcB : c' * v h ≤ B := mul_le_mul_of_nonneg_right (le_max_left _ _) hvh
  have hxl : ∀ l, (v (coeffMap θ l h) : ℝ) * Λ ^ l = ‖PowerSeries.coeff l (χ h)‖ * Λ ^ l := fun l => by
    rw [hχ, coeff_map_eta, hη]
  have hxl' : ∀ l, (v (coeffMap θ l h) : ℝ) * Λ ^ l ≤ v h := fun l => by
    rw [hxl]; exact theta_spec v η φ Λ θ c' hη harc hc1 hkey h l
  have hb''l : ∀ l, ‖b'' ^ l‖ ≤ Λ ^ l := fun l => by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hb'' l
  have hs1 : Summable fun l => eval (χ (coeffMap θ l h)) b * b'' ^ l := by
    refine summable_of_le_of_null (hnull h) _ (fun l => ?_)
    rw [norm_mul, ← hxl]
    exact mul_le_mul (norm_eval_le hΛ (by positivity) (theta_spec v η φ Λ θ c' hη harc hc1 hkey _) hb)
      (hb''l l) (norm_nonneg _) (by positivity)
  have hs2 : Summable fun l => σ (η (coeffMap θ l h)) * b'' ^ l := by
    refine summable_of_le_of_null (hnull h) _ (fun l => ?_)
    rw [norm_mul, hiso, coeff_map_eta]
    exact mul_le_mul_of_nonneg_left (hb''l l) (norm_nonneg _)
  set bt := σ.symm b''
  have hbt : ‖bt‖ ≤ Λ := by
    have := hiso bt; rw [show σ bt = b'' from σ.apply_symm_apply b''] at this; rw [← this]; exact hb''
  have hcont : Continuous σ := (AddMonoidHomClass.isometry_of_norm σ hiso).continuous
  have hT1 : ∑' l, σ (η (coeffMap θ l h)) * b'' ^ l = σ (eval (χ h) bt) := by
    have h1 := ((summable_eval hΛ (hnull h) hbt).hasSum).map σ hcont
    refine HasSum.tsum_eq ?_
    convert h1 using 1
    · ext l
      simp only [Function.comp_apply, map_mul, map_pow, coeff_map_eta, bt, AlgEquiv.apply_symm_apply]
    · rfl
  have hbb : ‖b + b''‖ ≤ Λ := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hb hb'')
  have e : (∑' l, eval (χ (coeffMap θ l h)) b * b'' ^ l) - eval (χ h) (b + b'') =
      ((∑' l, eval (χ (coeffMap θ l h)) b * b'' ^ l) - ∑' l, σ (η (coeffMap θ l h)) * b'' ^ l) +
      (σ (eval (χ h) bt) - σ (arcPoint φ bt h)) + (σ (arcPoint φ bt h) - arcPoint φ (b + b'') h) +
      (arcPoint φ (b + b'') h - eval (χ h) (b + b'')) := by rw [hT1]; ring
  rw [e]
  apply norm_add_four_le
  · rw [← hs1.tsum_sub hs2]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) (fun l => ?_)
    rw [← sub_mul, norm_mul, hσ]
    refine le_trans ?_ hcB
    calc ‖eval (χ (coeffMap θ l h)) b - arcPoint φ b (coeffMap θ l h)‖ * ‖b'' ^ l‖
        ≤ (c' * v (coeffMap θ l h)) * Λ ^ l :=
          mul_le_mul (approx_theta v η φ Λ θ c' hη harc hc0 hkey hnull _ hb) (hb''l l)
            (norm_nonneg _) (by positivity)
      _ = c' * (v (coeffMap θ l h) * Λ ^ l) := by ring
      _ ≤ c' * v h := mul_le_mul_of_nonneg_left (hxl' l) hc0
  · rw [← map_sub, hiso]
    exact (approx_theta v η φ Λ θ c' hη harc hc0 hkey hnull h hbt).trans hcB
  · refine (hD h).trans ?_
    have h1 : ‖arcPoint φ (b + b'') h‖ ≤ v h :=
      norm_eval_le hΛ (by positivity) (isBounded_arc v η φ Λ hη harc h) hbb
    calc cN * ‖arcPoint φ (b + b'') h‖ ≤ max cN 0 * ‖arcPoint φ (b + b'') h‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      _ ≤ max cN 0 * v h := mul_le_mul_of_nonneg_left h1 (le_max_right _ _)
      _ ≤ B := mul_le_mul_of_nonneg_right (le_max_right _ _) hvh
  · rw [norm_sub_rev]
    exact (approx_theta v η φ Λ θ c' hη harc hc0 hkey hnull h hbb).trans hcB

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.Arcs
