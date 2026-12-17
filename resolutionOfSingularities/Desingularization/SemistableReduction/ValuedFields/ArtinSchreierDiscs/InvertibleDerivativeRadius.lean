import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.CoordinateSubstitution
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.BoxContraction
universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.FlowTrajectory
open MvPowerSeries

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] {n : ℕ}
  (T : E →+* MvPowerSeries (Fin n) E) (bv : Fin n → E)

noncomputable def gramMatrix (m : Fin n) : MvPowerSeries (Fin n) E := T (bv m) - C (bv m)

noncomputable def matrix : Matrix (Fin n) (Fin n) E :=
  Matrix.of fun m l => coeff (Finsupp.single l 1) (T (bv m))

noncomputable def embedding (κ : E) (m : Fin n) : MvPowerSeries (Fin n) E := C κ⁻¹ * gramMatrix T bv m

variable {T bv}

lemma seriesMap_C (hT : ∀ x, constantCoeff (T x) = x) (κ : E) (m : Fin n) :
    constantCoeff (embedding T bv κ m) = 0 := by
  simp [embedding, gramMatrix, hT]

lemma coeff_seriesMap (κ : E) (m : Fin n) (K : Fin n →₀ ℕ) (hK : K ≠ 0) :
    coeff K (embedding T bv κ m) = κ⁻¹ * coeff K (T (bv m)) := by
  rw [embedding, coeff_C_mul, gramMatrix, map_sub, coeff_C, if_neg hK, sub_zero]

lemma seriesMap_linear (κ : E) (m l : Fin n) :
    coeff (Finsupp.single l 1) (embedding T bv κ m) = (κ⁻¹ • matrix T bv) m l := by
  rw [coeff_seriesMap κ m _ (by simp), Matrix.smul_apply, matrix, Matrix.of_apply, smul_eq_mul]

lemma translation_apply_eq (κ : E) (hκ : κ ≠ 0) (m : Fin n) : T (bv m) = C (bv m) + C κ * embedding T bv κ m := by
  rw [embedding, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hκ, map_one, one_mul, gramMatrix]; ring

theorem derivative_invertible (hT : ∀ x, constantCoeff (T x) = x) (hdet : (matrix T bv).det ≠ 0) (κ : E) (hκ : κ ≠ 0) :
    ∃ D : Fin n → MvPowerSeries (Fin n) E, (∀ i, constantCoeff (D i) = 0) ∧
      (∀ i l, coeff (Finsupp.single l 1) (D i) = (κ • (matrix T bv)⁻¹) i l) ∧
      (∀ m, subst D (embedding T bv κ m) = X m) ∧ (∀ i, subst (embedding T bv κ) (D i) = X i) := by
  classical
  set A := matrix T bv
  have hA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.2 hdet)
  have hA' : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.2 hdet)
  have h1 : (κ⁻¹ • A) * (κ • A⁻¹) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, hA, smul_smul, inv_mul_cancel₀ hκ, one_smul]
  have h2 : (κ • A⁻¹) * (κ⁻¹ • A) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, hA', smul_smul, mul_inv_cancel₀ hκ, one_smul]
  obtain ⟨D, hD0, hD1, hDE⟩ := AdditiveCurves.WeightedBoxes.exists_inv (embedding T bv κ) (κ⁻¹ • A) (κ • A⁻¹)
    (seriesMap_C hT κ) (seriesMap_linear κ) h1
  obtain ⟨H, hH0, _, hHD⟩ := AdditiveCurves.WeightedBoxes.exists_inv D (κ • A⁻¹) (κ⁻¹ • A) hD0 hD1 h2
  have hsD := hasSubst_of_constantCoeff_zero hD0
  have hsH := hasSubst_of_constantCoeff_zero hH0
  have hEH : embedding T bv κ = H := by
    funext m
    have := subst_comp_subst_apply hsD hsH (embedding T bv κ m)
    rw [hDE m, subst_X hsH, funext hHD, subst_X_self] at this
    exact this.symm
  refine ⟨D, hD0, hD1, hDE, fun i => ?_⟩
  rw [hEH]; exact hHD i

theorem norm_derivative_le {p : ℕ} [Fact p.Prime] [CharP E p]
    (hTle : ∀ x I, ‖coeff I (T x)‖ ≤ ‖x‖) (κ : E)
    (D : Fin n → MvPowerSeries (Fin n) E) (hD0 : ∀ i, constantCoeff (D i) = 0)
    (hT : ∀ x, constantCoeff (T x) = x)
    (hDl : ∀ i l, ‖coeff (Finsupp.single l 1) (D i)‖ ≤ 1) (hDE : ∀ m, subst D (embedding T bv κ m) = X m) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ i K, ‖coeff K (D i)‖ ≤ M ^ K.degree := by
  classical
  set β : ℝ := 1 + ‖κ‖⁻¹ * ∑ m, ‖bv m‖ with hβ
  have hβ1 : 1 ≤ β := by
    have : 0 ≤ ‖κ‖⁻¹ * ∑ m, ‖bv m‖ := mul_nonneg (inv_nonneg.2 (norm_nonneg _))
      (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    linarith
  have hF : ∀ m (J : Fin n →₀ ℕ), J ≠ 0 → ‖coeff J (embedding T bv κ m)‖ ≤ β ^ J.degree := by
    intro m J hJ
    rw [coeff_seriesMap κ m J hJ, norm_mul, norm_inv]
    have hdeg : J.degree ≠ 0 := fun h => hJ ((Finsupp.degree_eq_zero_iff J).1 h)
    calc ‖κ‖⁻¹ * ‖coeff J (T (bv m))‖ ≤ ‖κ‖⁻¹ * ∑ m, ‖bv m‖ :=
          mul_le_mul_of_nonneg_left ((hTle _ _).trans
            (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ m)))
            (inv_nonneg.2 (norm_nonneg _))
      _ ≤ β := by linarith
      _ ≤ β ^ J.degree := le_self_pow₀ hβ1 hdeg
  refine ⟨β ^ 2, one_le_pow₀ hβ1, fun i K => ?_⟩
  have hb := AdditiveCurves.WeightedBoxes.inv_bounded (p := p) (N := K.degree + 1) (by omega) (embedding T bv κ) D (seriesMap_C hT κ) hD0
    hβ1 hF hDl (fun m => by rw [hDE m]; exact AdditiveCurves.WeightedBoxes.BoxEquiv.refl _ _ _) K
    (AdditiveCurves.WeightedBoxes.boxBound_degree p (Fact.out : p.Prime).two_le K) i
  have h2 : 1 ≤ β ^ 2 := one_le_pow₀ hβ1
  calc ‖coeff K (D i)‖ ≤ ‖coeff K (D i)‖ * β ^ 2 := le_mul_of_one_le_right (norm_nonneg _) h2
    _ ≤ (β ^ 2) ^ K.degree := hb

end

section

theorem exists_radius_pos {ι : Type*} (δ : ι → ℕ → ℝ) (hδ0 : ∀ i d, 0 ≤ δ i d) (M : ℝ) (hM : 1 ≤ M)
    (hb : ∀ i d, δ i d ≤ M ^ d) (i₁ : ι) (h1 : 0 < δ i₁ 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ (∀ i d, 0 < d → δ i d * ρ ^ d ≤ 1) ∧
      ∀ r : ℝ, 1 < r → ∃ i d, 0 < d ∧ 1 < δ i d * (ρ * r) ^ d := by
  set Rad : Set ℝ := {r | 0 ≤ r ∧ ∀ i d, 0 < d → δ i d * r ^ d ≤ 1} with hRad
  have hM0 : 0 < M := by linarith
  have hmem : M⁻¹ ∈ Rad := ⟨inv_nonneg.2 hM0.le, fun i d _ => by
    calc δ i d * M⁻¹ ^ d ≤ M ^ d * M⁻¹ ^ d :=
          mul_le_mul_of_nonneg_right (hb i d) (pow_nonneg (inv_nonneg.2 hM0.le) _)
      _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ hM0.ne', one_pow]⟩
  have hbdd : BddAbove Rad := ⟨(δ i₁ 1)⁻¹, fun r hr => by
    have := hr.2 i₁ 1 one_pos
    rw [pow_one] at this
    rw [← one_div, le_div_iff₀ h1]
    linarith [mul_comm r (δ i₁ 1)]⟩
  have hne : Rad.Nonempty := ⟨_, hmem⟩
  set ρ := sSup Rad
  have hρpos : 0 < ρ := lt_of_lt_of_le (inv_pos.2 hM0) (le_csSup hbdd hmem)
  refine ⟨ρ, hρpos, fun i d hd => ?_, fun r hr => ?_⟩
  · have hc : Filter.Tendsto (fun r : ℝ => δ i d * r ^ d) (nhdsWithin ρ (Set.Iio ρ))
        (nhds (δ i d * ρ ^ d)) :=
      ((continuous_const.mul (continuous_pow d)).tendsto ρ).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hc ?_
    filter_upwards [Ioo_mem_nhdsLT hρpos] with r hr
    obtain ⟨r', hr', hrr'⟩ := exists_lt_of_lt_csSup hne hr.2
    calc δ i d * r ^ d ≤ δ i d * r' ^ d :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1.le hrr'.le d) (hδ0 i d)
      _ ≤ 1 := hr'.2 i d hd
  · have hnot : ρ * r ∉ Rad := fun h => by
      have := le_csSup hbdd h
      nlinarith
    simp only [hRad, Set.mem_ofPred_eq, not_and, not_forall, not_le] at hnot
    obtain ⟨i, d, hd, h⟩ := hnot (by positivity)
    exact ⟨i, d, hd, h⟩

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.FlowTrajectory
