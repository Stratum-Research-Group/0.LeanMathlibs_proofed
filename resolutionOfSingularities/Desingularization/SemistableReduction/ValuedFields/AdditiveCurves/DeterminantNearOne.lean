import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.RefinedChartIndex
universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.WeightedBoxes
open MvPowerSeries

variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_permutation_term {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) (x : P) :
    ‖(Equiv.Perm.sign σ : ℤ) • x‖ = ‖x‖ := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

lemma det_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι P)
    (hM : ∀ i j, ‖M i j‖ ≤ 1) : ‖M.det‖ ≤ 1 := by
  rw [Matrix.det_apply]
  refine sum_le _ _ zero_le_one fun σ _ => ?_
  rw [Units.smul_def, norm_permutation_term, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => _root_.norm_nonneg _) fun i _ => hM _ _

lemma prod_sub_one_le {ι : Type*} (s : Finset ι) (x : ι → P) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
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
    exact (mul_le_of_le_one_left (_root_.norm_nonneg _) hxa).trans
      (ih fun i hi => hx i (Finset.mem_insert_of_mem hi))

theorem inv_of_near_one {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι P) {δ : ℝ}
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
    · refine prod_sub_one_le _ _ hδ0 hδ.le fun i _ => ?_
      have := hA i i; rwa [Matrix.one_apply_eq] at this
    · refine sum_le _ _ hδ0 fun σ hσ => ?_
      rw [Units.smul_def, norm_permutation_term, norm_prod]
      have hσ1 : σ ≠ 1 := (Finset.mem_erase.1 hσ).1
      obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := by
        by_contra h; push Not at h; exact hσ1 (Equiv.ext h)
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      have h1 : ‖A (σ i) i‖ ≤ δ := by
        have := hA (σ i) i; rwa [Matrix.one_apply_ne hi, sub_zero] at this
      calc ‖A (σ i) i‖ * ∏ j ∈ Finset.univ.erase i, ‖A (σ j) j‖ ≤ δ * 1 :=
            mul_le_mul h1 (Finset.prod_le_one₀ (fun _ _ => _root_.norm_nonneg _) fun j _ => hA1 _ _)
              (Finset.prod_nonneg fun _ _ => _root_.norm_nonneg _) hδ0
        _ = δ := mul_one δ
  have hdet1 : ‖A.det‖ = 1 := by
    have h1 : ‖A.det‖ ≤ 1 := det_le_one A hA1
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
  refine det_le_one _ fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]; split_ifs <;> simp
  · exact hA1 a b

section
variable {n : ℕ}

lemma WeightedBox.add {f g : MvPowerSeries (Fin n) P} {α ρ : ℝ} {K : Fin n →₀ ℕ} (hf : WeightedBox f α ρ K)
    (hg : WeightedBox g α ρ K) : WeightedBox (f + g) α ρ K := fun K' hK' => by
  rw [map_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf K' hK') (hg K' hK'))

lemma WeightedBox.of_X (K : Fin n →₀ ℕ) (i : Fin n) : WeightedBox (X i : MvPowerSeries (Fin n) P) 1 1 K :=
  fun K' _ => by
  classical
  rw [coeff_X]; split_ifs <;> simp

lemma WeightedBox.pow_sub {a b : MvPowerSeries (Fin n) P} {δ : ℝ} {K : Fin n →₀ ℕ} (hδ0 : 0 ≤ δ)
    (ha : WeightedBox a 1 1 K) (hb : WeightedBox b 1 1 K) (hab : WeightedBox (a - b) δ 1 K) :
    ∀ e : ℕ, WeightedBox (a ^ e - b ^ e) δ 1 K
  | 0 => fun K' _ => by simp; positivity
  | e + 1 => by
    have e1 : a ^ (e + 1) - b ^ (e + 1) = (a - b) * a ^ e + b * (a ^ e - b ^ e) := by ring
    rw [e1]
    have h1 := WeightedBox.mul hδ0 (by positivity) zero_le_one hab (WeightedBox.pow zero_le_one zero_le_one ha e)
    have h2 := WeightedBox.mul zero_le_one hδ0 zero_le_one hb (WeightedBox.pow_sub hδ0 ha hb hab e)
    rw [one_pow, mul_one] at h1; rw [one_mul] at h2
    exact h1.add h2

lemma WeightedBox.prod_sub {a b : Fin n → MvPowerSeries (Fin n) P} {δ : ℝ} {K : Fin n →₀ ℕ} (hδ0 : 0 ≤ δ)
    (ha : ∀ i, WeightedBox (a i) 1 1 K) (hb : ∀ i, WeightedBox (b i) 1 1 K) (hab : ∀ i, WeightedBox (a i - b i) δ 1 K)
    (J : Fin n →₀ ℕ) (s : Finset (Fin n)) :
    WeightedBox ((∏ i ∈ s, a i ^ J i) - ∏ i ∈ s, b i ^ J i) δ 1 K := by
  classical
  have hprod : ∀ (c : Fin n → MvPowerSeries (Fin n) P), (∀ i, WeightedBox (c i) 1 1 K) →
      ∀ s : Finset (Fin n), WeightedBox (∏ i ∈ s, c i ^ J i) 1 1 K := fun c hc s => by
    have := WeightedBox.prod s (f := fun i => c i ^ J i) (α := fun _ => 1) (fun _ => zero_le_one)
      zero_le_one (fun i _ => by simpa using WeightedBox.pow zero_le_one zero_le_one (hc i) (J i))
    simpa using this
  induction s using Finset.induction_on with
  | empty => intro K' _; simp; positivity
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    have e1 : a i ^ J i * ∏ j ∈ s, a j ^ J j - b i ^ J i * ∏ j ∈ s, b j ^ J j =
        (a i ^ J i - b i ^ J i) * ∏ j ∈ s, a j ^ J j + b i ^ J i * ((∏ j ∈ s, a j ^ J j) -
          ∏ j ∈ s, b j ^ J j) := by ring
    rw [e1]
    have h1 := WeightedBox.mul hδ0 zero_le_one zero_le_one
      (WeightedBox.pow_sub hδ0 (ha i) (hb i) (hab i) (J i)) (hprod a ha s)
    have h2 := WeightedBox.mul zero_le_one hδ0 zero_le_one
      (by simpa using WeightedBox.pow zero_le_one zero_le_one (hb i) (J i)) ih
    rw [mul_one] at h1; rw [one_mul] at h2
    exact h1.add h2

end

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.WeightedBoxes
