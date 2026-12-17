import Desingularization.LogResolution.UniformizationStates.OrthogonalTaylorChart
universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.TaylorCharts
open MvPowerSeries

variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_sign_zsmul {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) (x : P) :
    ‖(Equiv.Perm.sign σ : ℤ) • x‖ = ‖x‖ := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

lemma norm_det_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι P)
    (hM : ∀ i j, ‖M i j‖ ≤ 1) : ‖M.det‖ ≤ 1 := by
  rw [Matrix.det_apply]
  refine Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.norm_sum_le_of_forall_norm_le _ _ zero_le_one fun σ _ => ?_
  rw [Units.smul_def, norm_sign_zsmul, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => hM _ _

lemma norm_prod_sub_one_le {ι : Type*} (s : Finset ι) (x : ι → P) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hx : ∀ i ∈ s, ‖x i - 1‖ ≤ δ) : ‖(∏ i ∈ s, x i) - 1‖ ≤ δ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hδ0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hxa : ‖x a‖ ≤ 1 := by
      have := IsUltrametricDist.norm_add_le_max (x a - 1) 1
      rw [sub_add_cancel, norm_one] at this
      exact this.trans (max_le ((hx a (Finset.mem_insert_self _ _)).trans hδ1) le_rfl)
    have e : x a * ∏ i ∈ s, x i - 1 = x a * ((∏ i ∈ s, x i) - 1) + (x a - 1) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le ?_ (hx a (Finset.mem_insert_self _ _)))
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hxa).trans
      (ih fun i hi => hx i (Finset.mem_insert_of_mem hi))

theorem isUnit_det_and_norm_inv_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι P) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ < 1) (hA : ∀ i j, ‖A i j - (1 : Matrix ι ι P) i j‖ ≤ δ) :
    IsUnit A.det ∧ ∀ i j, ‖A⁻¹ i j‖ ≤ 1 := by
  classical
  have hA1 : ∀ i j, ‖A i j‖ ≤ 1 := fun i j => by
    have := IsUltrametricDist.norm_add_le_max (A i j - (1 : Matrix ι ι P) i j)
      ((1 : Matrix ι ι P) i j)
    rw [sub_add_cancel] at this
    refine this.trans (max_le ((hA i j).trans hδ.le) ?_)
    rw [Matrix.one_apply]; split_ifs <;> simp
  have hdet : ‖A.det - 1‖ ≤ δ := by
    rw [Matrix.det_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ 1)]
    simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq]
    rw [add_sub_right_comm]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · refine norm_prod_sub_one_le _ _ hδ0 hδ.le fun i _ => ?_
      have := hA i i; rwa [Matrix.one_apply_eq] at this
    · refine Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.norm_sum_le_of_forall_norm_le _ _ hδ0 fun σ hσ => ?_
      rw [Units.smul_def, norm_sign_zsmul, norm_prod]
      have hσ1 : σ ≠ 1 := (Finset.mem_erase.1 hσ).1
      obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := by
        by_contra h; push Not at h; exact hσ1 (Equiv.ext h)
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      have h1 : ‖A (σ i) i‖ ≤ δ := by
        have := hA (σ i) i; rwa [Matrix.one_apply_ne hi, sub_zero] at this
      calc ‖A (σ i) i‖ * ∏ j ∈ Finset.univ.erase i, ‖A (σ j) j‖ ≤ δ * 1 :=
            mul_le_mul h1 (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => hA1 _ _)
              (Finset.prod_nonneg fun _ _ => norm_nonneg _) hδ0
        _ = δ := mul_one δ
  have hdet1 : ‖A.det‖ = 1 := by
    have h1 : ‖A.det‖ ≤ 1 := norm_det_le_one A hA1
    refine le_antisymm h1 ?_
    by_contra hlt; push Not at hlt
    have := IsUltrametricDist.norm_add_le_max (1 - A.det) A.det
    rw [sub_add_cancel, norm_one, norm_sub_rev] at this
    have : (1 : ℝ) ≤ δ := by
      rcases le_max_iff.1 this with h | h
      · exact h.trans hdet
      · linarith
    linarith
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.2 (fun h => by simp [h] at hdet1)
  refine ⟨hunit, fun i j => ?_⟩
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, norm_mul, Ring.inverse_eq_inv', norm_inv,
    hdet1, inv_one, one_mul, Matrix.adjugate_apply]
  refine norm_det_le_one _ fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]; split_ifs <;> simp
  · exact hA1 a b

section
variable {n : ℕ}

lemma _root_.Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound.add_of_common_bound {f g : MvPowerSeries (Fin n) P} {α ρ : ℝ} {K : Fin n →₀ ℕ} (hf : Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound f α ρ K)
    (hg : Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound g α ρ K) : Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound (f + g) α ρ K := fun K' hK' => by
  rw [map_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf K' hK') (hg K' hK'))

lemma _root_.Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound.hasWeightedCoeffBound_X (K : Fin n →₀ ℕ) (i : Fin n) : Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound (X i : MvPowerSeries (Fin n) P) 1 1 K :=
  fun K' _ => by
  classical
  rw [coeff_X]; split_ifs <;> simp

lemma _root_.Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound.pow_sub_pow {a b : MvPowerSeries (Fin n) P} {δ : ℝ} {K : Fin n →₀ ℕ} (hδ0 : 0 ≤ δ)
    (ha : Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound a 1 1 K) (hb : Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound b 1 1 K) (hab : Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound (a - b) δ 1 K) :
    ∀ e : ℕ, Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound (a ^ e - b ^ e) δ 1 K
  | 0 => fun K' _ => by simp; positivity
  | e + 1 => by
    have e1 : a ^ (e + 1) - b ^ (e + 1) = (a - b) * a ^ e + b * (a ^ e - b ^ e) := by ring
    rw [e1]
    have h1 := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound.mul hδ0 (by positivity) zero_le_one hab (Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound.pow zero_le_one zero_le_one ha e)
    have h2 := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound.mul zero_le_one hδ0 zero_le_one hb (Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound.pow_sub_pow hδ0 ha hb hab e)
    rw [one_pow, mul_one] at h1; rw [one_mul] at h2
    exact h1.add_of_common_bound h2

lemma _root_.Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound.prod_pow_sub {a b : Fin n → MvPowerSeries (Fin n) P} {δ : ℝ} {K : Fin n →₀ ℕ}
    (hδ0 : 0 ≤ δ)
    (ha : ∀ i, Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound (a i) 1 1 K) (hb : ∀ i, Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound (b i) 1 1 K) (hab : ∀ i, Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound (a i - b i) δ 1 K)
    (J : Fin n →₀ ℕ) (s : Finset (Fin n)) :
    Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound ((∏ i ∈ s, a i ^ J i) - ∏ i ∈ s, b i ^ J i) δ 1 K := by
  classical
  have hprod : ∀ (c : Fin n → MvPowerSeries (Fin n) P), (∀ i, Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound (c i) 1 1 K) →
      ∀ s : Finset (Fin n), Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound (∏ i ∈ s, c i ^ J i) 1 1 K := fun c hc s => by
    have := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound.prod s (f := fun i => c i ^ J i) (α := fun _ => 1) (fun _ => zero_le_one)
      zero_le_one
      (fun i _ => by simpa using Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound.pow zero_le_one zero_le_one (hc i) (J i))
    simpa using this
  induction s using Finset.induction_on with
  | empty => intro K' _; simp; positivity
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    have e1 : a i ^ J i * ∏ j ∈ s, a j ^ J j - b i ^ J i * ∏ j ∈ s, b j ^ J j =
        (a i ^ J i - b i ^ J i) * ∏ j ∈ s, a j ^ J j + b i ^ J i * ((∏ j ∈ s, a j ^ J j) -
          ∏ j ∈ s, b j ^ J j) := by ring
    rw [e1]
    have h1 := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound.mul hδ0 zero_le_one zero_le_one
      (Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound.pow_sub_pow hδ0 (ha i) (hb i) (hab i) (J i)) (hprod a ha s)
    have h2 := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound.mul zero_le_one hδ0 zero_le_one
      (by simpa using Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.HasWeightedCoeffBound.pow zero_le_one zero_le_one (hb i) (J i)) ih
    rw [mul_one] at h1; rw [one_mul] at h2
    exact h1.add_of_common_bound h2

end

end Desingularization.LogResolution.AlgClosedValuedFields.TaylorCharts
