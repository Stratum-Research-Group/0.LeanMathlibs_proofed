import Desingularization.SemistableReduction.PthRootSeries.CoordinateLineSubstitution
import Desingularization.CompleteValuedFields.SubstApproxCoeffBound
universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.ScaledTaylorSystem
open MvPowerSeries

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] {n : ℕ}
  (T : E →+* MvPowerSeries (Fin n) E) (bv : Fin n → E)

noncomputable def taylorSystem (m : Fin n) : MvPowerSeries (Fin n) E := T (bv m) - C (bv m)

noncomputable def linearPartMatrix : Matrix (Fin n) (Fin n) E :=
  Matrix.of fun m l => coeff (Finsupp.single l 1) (T (bv m))

noncomputable def scaledTaylorSystem (κ : E) (m : Fin n) : MvPowerSeries (Fin n) E := C κ⁻¹ * taylorSystem T bv m

variable {T bv}

lemma constantCoeff_scaledTaylorSystem (hT : ∀ x, constantCoeff (T x) = x) (κ : E) (m : Fin n) :
    constantCoeff (scaledTaylorSystem T bv κ m) = 0 := by
  simp [scaledTaylorSystem, taylorSystem, hT]

lemma coeff_scaledTaylorSystem (κ : E) (m : Fin n) (K : Fin n →₀ ℕ) (hK : K ≠ 0) :
    coeff K (scaledTaylorSystem T bv κ m) = κ⁻¹ * coeff K (T (bv m)) := by
  rw [scaledTaylorSystem, coeff_C_mul, taylorSystem, map_sub, coeff_C, if_neg hK, sub_zero]

lemma coeff_single_one_scaledTaylorSystem (κ : E) (m l : Fin n) :
    coeff (Finsupp.single l 1) (scaledTaylorSystem T bv κ m) = (κ⁻¹ • linearPartMatrix T bv) m l := by
  rw [coeff_scaledTaylorSystem κ m _ (by simp), Matrix.smul_apply, linearPartMatrix, Matrix.of_apply, smul_eq_mul]

lemma eq_C_add_C_mul_scaledTaylorSystem (κ : E) (hκ : κ ≠ 0) (m : Fin n) : T (bv m) = C (bv m) + C κ * scaledTaylorSystem T bv κ m := by
  rw [scaledTaylorSystem, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hκ, map_one, one_mul, taylorSystem]; ring

theorem exists_subst_inverse_scaledTaylorSystem (hT : ∀ x, constantCoeff (T x) = x) (hdet : (linearPartMatrix T bv).det ≠ 0) (κ : E) (hκ : κ ≠ 0) :
    ∃ D : Fin n → MvPowerSeries (Fin n) E, (∀ i, constantCoeff (D i) = 0) ∧
      (∀ i l, coeff (Finsupp.single l 1) (D i) = (κ • (linearPartMatrix T bv)⁻¹) i l) ∧
      (∀ m, subst D (scaledTaylorSystem T bv κ m) = X m) ∧ (∀ i, subst (scaledTaylorSystem T bv κ) (D i) = X i) := by
  classical
  set A := linearPartMatrix T bv
  have hA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.2 hdet)
  have hA' : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.2 hdet)
  have h1 : (κ⁻¹ • A) * (κ • A⁻¹) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, hA, smul_smul, inv_mul_cancel₀ hκ, one_smul]
  have h2 : (κ • A⁻¹) * (κ⁻¹ • A) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, hA', smul_smul, mul_inv_cancel₀ hκ, one_smul]
  obtain ⟨D, hD0, hD1, hDE⟩ := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.exists_subst_inverse_of_mul_eq_one (scaledTaylorSystem T bv κ) (κ⁻¹ • A) (κ • A⁻¹)
    (constantCoeff_scaledTaylorSystem hT κ) (coeff_single_one_scaledTaylorSystem κ) h1
  obtain ⟨H, hH0, _, hHD⟩ := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.exists_subst_inverse_of_mul_eq_one D (κ • A⁻¹) (κ⁻¹ • A) hD0 hD1 h2
  have hsD := hasSubst_of_constantCoeff_zero hD0
  have hsH := hasSubst_of_constantCoeff_zero hH0
  have hEH : scaledTaylorSystem T bv κ = H := by
    funext m
    have := subst_comp_subst_apply hsD hsH (scaledTaylorSystem T bv κ m)
    rw [hDE m, subst_X hsH, funext hHD, subst_X_eq_self] at this
    exact this.symm
  refine ⟨D, hD0, hD1, hDE, fun i => ?_⟩
  rw [hEH]; exact hHD i

theorem exists_norm_coeff_inverse_le_pow_degree {p : ℕ} [Fact p.Prime] [CharP E p]
    (hTle : ∀ x I, ‖coeff I (T x)‖ ≤ ‖x‖) (κ : E)
    (D : Fin n → MvPowerSeries (Fin n) E) (hD0 : ∀ i, constantCoeff (D i) = 0)
    (hT : ∀ x, constantCoeff (T x) = x)
    (hDl : ∀ i l, ‖coeff (Finsupp.single l 1) (D i)‖ ≤ 1) (hDE : ∀ m, subst D (scaledTaylorSystem T bv κ m) = X m) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ i K, ‖coeff K (D i)‖ ≤ M ^ K.degree := by
  classical
  set β : ℝ := 1 + ‖κ‖⁻¹ * ∑ m, ‖bv m‖ with hβ
  have hβ1 : 1 ≤ β := by
    have : 0 ≤ ‖κ‖⁻¹ * ∑ m, ‖bv m‖ := mul_nonneg (inv_nonneg.2 (norm_nonneg _))
      (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    linarith
  have hF : ∀ m (J : Fin n →₀ ℕ), J ≠ 0 → ‖coeff J (scaledTaylorSystem T bv κ m)‖ ≤ β ^ J.degree := by
    intro m J hJ
    rw [coeff_scaledTaylorSystem κ m J hJ, norm_mul, norm_inv]
    have hdeg : J.degree ≠ 0 := fun h => hJ ((Finsupp.degree_eq_zero_iff J).1 h)
    calc ‖κ‖⁻¹ * ‖coeff J (T (bv m))‖ ≤ ‖κ‖⁻¹ * ∑ m, ‖bv m‖ :=
          mul_le_mul_of_nonneg_left ((hTle _ _).trans
            (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ m)))
            (inv_nonneg.2 (norm_nonneg _))
      _ ≤ β := by linarith
      _ ≤ β ^ J.degree := le_self_pow₀ hβ1 hdeg
  refine ⟨β ^ 2, one_le_pow₀ hβ1, fun i K => ?_⟩
  have hb := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.norm_coeff_inverse_le_of_coeffEqOnBox_subst (p := p) (N := K.degree + 1) (by omega) (scaledTaylorSystem T bv κ) D (constantCoeff_scaledTaylorSystem hT κ) hD0
    hβ1 hF hDl (fun m => by rw [hDE m]; exact Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.CoeffEqOnBox.refl _ _ _) K
    (Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.isInBox_degree_add_one p (Fact.out : p.Prime).two_le K) i
  have h2 : 1 ≤ β ^ 2 := one_le_pow₀ hβ1
  calc ‖coeff K (D i)‖ ≤ ‖coeff K (D i)‖ * β ^ 2 := le_mul_of_one_le_right (norm_nonneg _) h2
    _ ≤ (β ^ 2) ^ K.degree := hb

end

section

theorem exists_convergence_radius {ι : Type*} (δ : ι → ℕ → ℝ) (hδ0 : ∀ i d, 0 ≤ δ i d) (M : ℝ) (hM : 1 ≤ M)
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

end Desingularization.SemistableReduction.ArtinSchreierDiscs.ScaledTaylorSystem
