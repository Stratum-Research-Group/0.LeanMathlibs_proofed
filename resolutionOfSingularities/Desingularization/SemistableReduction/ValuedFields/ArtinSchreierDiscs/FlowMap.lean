import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.InvertibleDerivativeRadius
universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.FlowTrajectory
open MvPowerSeries

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] {n : ℕ}

noncomputable def inverseFlow (T : E →+* MvPowerSeries (Fin n) E) (z : Fin n → PowerSeries E)
    (hz : ∀ i, constantCoeff (z i) = 0) : E →+* PowerSeries E :=
  ((substAlgHom (hasSubst_of_constantCoeff_zero hz)).toRingHom).comp T

lemma flowMap_apply (T : E →+* MvPowerSeries (Fin n) E) (z : Fin n → PowerSeries E)
    (hz : ∀ i, constantCoeff (z i) = 0) (x : E) : inverseFlow T z hz x = subst z (T x) := by
  simp [inverseFlow]

theorem exists_flow {p : ℕ} [Fact p.Prime] [CharP E p] (T : E →+* MvPowerSeries (Fin n) E)
    (hT0 : ∀ x, constantCoeff (T x) = x) (hTle : ∀ x I, ‖coeff I (T x)‖ ≤ ‖x‖)
    (bv : Fin n → E) (hdet : (matrix T bv).det ≠ 0) (i₀ : Fin n) (S : Set E)
    (hS : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ S, ‖x‖ = r) :
    ∃ (lam κ c : E) (D : Fin n → MvPowerSeries (Fin n) E),
      lam ∈ S ∧ lam ≠ 0 ∧ κ ≠ 0 ∧ κ * c = lam ∧ (∀ i, constantCoeff (D i) = 0) ∧
      (∀ m, subst D (embedding T bv κ m) = X m) ∧ (∀ i, subst (embedding T bv κ) (D i) = X i) ∧
      (∀ i d, 0 < d → ‖coeff (Finsupp.single i₀ d) (D i)‖ * ‖c‖ ^ d ≤ 1) ∧
      (∀ r : ℝ, 1 < r → ∃ i d, 0 < d ∧ 1 < ‖coeff (Finsupp.single i₀ d) (D i)‖ * (‖c‖ * r) ^ d) := by
  classical
  set A := matrix T bv with hAdef
  set Bm : ℝ := ∑ i, ∑ l, ‖A⁻¹ i l‖ with hBm
  have hBm0 : 0 ≤ Bm := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  obtain ⟨κ, -, hκn⟩ := hS (1 + Bm)⁻¹ (by positivity)
  have hκ : κ ≠ 0 := fun h => by
    rw [h, norm_zero] at hκn
    exact (by positivity : (0:ℝ) < (1 + Bm)⁻¹).ne hκn
  obtain ⟨D, hD0, hD1, hDE, hED⟩ := derivative_invertible hT0 hdet κ hκ
  have hDl : ∀ i l, ‖coeff (Finsupp.single l 1) (D i)‖ ≤ 1 := by
    intro i l
    rw [hD1, Matrix.smul_apply, smul_eq_mul, norm_mul, hκn]
    have hle : ‖A⁻¹ i l‖ ≤ Bm :=
      (Finset.single_le_sum (f := fun l => ‖A⁻¹ i l‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ l)).trans
        (Finset.single_le_sum (f := fun i => ∑ l, ‖A⁻¹ i l‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i))
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  obtain ⟨M, hM, hMb⟩ := norm_derivative_le (p := p) hTle κ D hD0 hT0 hDl hDE
  have hA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.2 hdet)
  obtain ⟨i₁, hi₁⟩ : ∃ i₁, A⁻¹ i₁ i₀ ≠ 0 := by
    by_contra h
    push Not at h
    have := congrFun (congrFun hA i₀) i₀
    rw [Matrix.mul_apply, Finset.sum_eq_zero (fun k _ => by rw [h k, mul_zero]),
      Matrix.one_apply_eq] at this
    exact zero_ne_one this
  set δ : Fin n → ℕ → ℝ := fun i d => ‖coeff (Finsupp.single i₀ d) (D i)‖
  have h1 : 0 < δ i₁ 1 := by
    simp only [δ]
    rw [hD1, Matrix.smul_apply, smul_eq_mul, norm_mul]
    exact mul_pos (norm_pos_iff.2 hκ) (norm_pos_iff.2 hi₁)
  obtain ⟨ρ, hρ, hρ1, hρ2⟩ := exists_radius_pos δ (fun _ _ => norm_nonneg _) M hM
    (fun i d => by simpa [δ, Finsupp.degree_single] using hMb i (Finsupp.single i₀ d)) i₁ h1
  obtain ⟨lam, hlS, hlam⟩ := hS (ρ * ‖κ‖) (by positivity)
  have hlam0 : lam ≠ 0 := fun h => by
    rw [h, norm_zero] at hlam
    exact (mul_pos hρ (norm_pos_iff.2 hκ)).ne hlam
  have hc : ‖lam * κ⁻¹‖ = ρ := by
    rw [norm_mul, norm_inv, hlam, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 hκ), mul_one]
  refine ⟨lam, κ, lam * κ⁻¹, D, hlS, hlam0, hκ, by field_simp, hD0, hDE, hED, fun i d hd => ?_,
    fun r hr => ?_⟩
  · rw [hc]; exact hρ1 i d hd
  · rw [hc]; exact hρ2 r hr

end

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] {n : ℕ}
  {T : E →+* MvPowerSeries (Fin n) E} (hT0 : ∀ x, constantCoeff (T x) = x)

lemma solution_const {i₀ : Fin n} (c : E) {D : Fin n → MvPowerSeries (Fin n) E}
    (hD0 : ∀ i, constantCoeff (D i) = 0) (i : Fin n) :
    constantCoeff (subst (axis i₀ c) (D i)) = 0 := by
  rw [constantCoeff_subst_zero (axis_C i₀ c), hD0]

include hT0 in
lemma flowMap_const (z : Fin n → PowerSeries E) (hz : ∀ i, constantCoeff (z i) = 0) (x : E) :
    PowerSeries.coeff 0 (inverseFlow T z hz x) = x := by
  show coeff (Finsupp.single () 0) _ = _
  rw [Finsupp.single_zero, coeff_zero_eq_constantCoeff_apply, flowMap_apply,
    constantCoeff_subst_zero hz, hT0]

lemma flowMap_le (hTle : ∀ x I, ‖coeff I (T x)‖ ≤ ‖x‖) (z : Fin n → PowerSeries E)
    (hz : ∀ i, constantCoeff (z i) = 0) (hz1 : ∀ i d, ‖PowerSeries.coeff d (z i)‖ ≤ 1) (x : E)
    (m : ℕ) :
    ‖PowerSeries.coeff m (inverseFlow T z hz x)‖ ≤ ‖x‖ := by
  rw [flowMap_apply]
  exact norm_coeff_subst_le hz (fun s e => by rw [Finsupp.unique_single e]; exact hz1 s _) (T x)
    (norm_nonneg x) (hTle x) (Finsupp.single () m)

lemma flowMap_eq_self (z : Fin n → PowerSeries E) (hz : ∀ i, constantCoeff (z i) = 0) (x : E)
    (hx : T x = C x) : inverseFlow T z hz x = PowerSeries.C x := by
  rw [flowMap_apply, hx, subst_C]; rfl

lemma flowMap_unit (z : Fin n → PowerSeries E) (hz : ∀ i, constantCoeff (z i) = 0) (u : E) (m : Fin n)
    (hu : T u = C u + X m) : inverseFlow T z hz u = PowerSeries.C u + z m := by
  rw [flowMap_apply, hu, ← substAlgHom_apply (hasSubst_of_constantCoeff_zero hz), map_add,
    substAlgHom_apply, substAlgHom_apply, subst_C, subst_X (hasSubst_of_constantCoeff_zero hz)]; rfl

lemma solution_eq {bv : Fin n → E} {κ c : E} {i₀ : Fin n} {D : Fin n → MvPowerSeries (Fin n) E}
    (hD0 : ∀ i, constantCoeff (D i) = 0) (hDE : ∀ m, subst D (embedding T bv κ m) = X m) (m : Fin n) :
    subst (fun i => subst (axis i₀ c) (D i)) (embedding T bv κ m) = axis i₀ c m := by
  rw [← subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hD0)
    (hasSubst_of_constantCoeff_zero (axis_C i₀ c)), hDE,
    subst_X (hasSubst_of_constantCoeff_zero (axis_C i₀ c))]

lemma flowMap_boundary {bv : Fin n → E} {lam κ c : E} (hκ : κ ≠ 0) (hκc : κ * c = lam) {i₀ : Fin n}
    {D : Fin n → MvPowerSeries (Fin n) E} (hD0 : ∀ i, constantCoeff (D i) = 0)
    (hDE : ∀ m, subst D (embedding T bv κ m) = X m) (m : Fin n) :
    inverseFlow T (fun i => subst (axis i₀ c) (D i)) (solution_const c hD0) (bv m) =
      PowerSeries.C (bv m) + if m = i₀ then PowerSeries.C lam * PowerSeries.X else 0 := by
  have hs := hasSubst_of_constantCoeff_zero (solution_const (i₀ := i₀) c hD0)
  rw [flowMap_apply, translation_apply_eq κ hκ m, ← substAlgHom_apply hs, map_add, map_mul, substAlgHom_apply,
    substAlgHom_apply, substAlgHom_apply, subst_C, subst_C, solution_eq hD0 hDE m, axis]
  split_ifs
  · rw [← mul_assoc, ← hκc, map_mul]; rfl
  · rw [mul_zero]; rfl

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.FlowTrajectory
