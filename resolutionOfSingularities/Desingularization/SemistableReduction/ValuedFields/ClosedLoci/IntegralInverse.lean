import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.OrderFiltration
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.HullPoints.FormalInverse

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {R : Type u} [CommRing R]

lemma linearCombination_matrix {A B : Matrix σ σ R} (hAB : A * B = 1) (Y : σ → MvPowerSeries σ R)
    (m : σ) : ∑ l, A m l • ∑ l', B l l' • Y l' = Y m := by
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have : ∀ l', ∑ l, A m l * B l l' = (A * B) m l' := fun l' => (Matrix.mul_apply).symm
  simp only [this, hAB, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

lemma subst_linearPart {τ : Type} {G : σ → MvPowerSeries τ R} (hG : ∀ i, Order 1 (G i))
    (c : σ → R) (f : MvPowerSeries σ R) :
    subst G (∑ l, c l • X l + f) = ∑ l, c l • G l + subst G f := by
  have hs := hasSubst_of_order_pos hG
  rw [← substAlgHom_apply hs, map_add, map_sum]
  simp only [map_smul, substAlgHom_apply, subst_X hs]

theorem subst_inverse {E : σ → MvPowerSeries σ R} {A B : Matrix σ σ R}
    (hE0 : ∀ m, constantCoeff (E m) = 0) (hE1 : ∀ m l, coeff (Finsupp.single l 1) (E m) = A m l)
    (hAB : A * B = 1) :
    (∀ m, Order 1 (groupInvariant E A B m)) ∧
      (∀ m l, coeff (Finsupp.single l 1) (groupInvariant E A B m) = B m l) ∧
      ∀ m, subst (groupInvariant E A B) (E m) = X m := by
  have hGc : ∀ m K, coeff K (groupInvariant E A B m) = coeff K (square E A B (K.degree + 1) m) :=
    fun m K => coeff_inverse E A B m K
  have hGj : ∀ j m, Order (j + 1) (groupInvariant E A B m - square E A B (j + 1) m) := by
    intro j m K hK
    rw [map_sub, hGc, approx_stable hE0 hE1 K m (j + 1) (by omega), sub_self]
  have hG0 : ∀ m, Order 1 (groupInvariant E A B m) := fun m => by
    intro K hK
    rw [hGc]; exact order_approx_sub hE0 hE1 _ m K hK
  refine ⟨hG0, fun m l => ?_, fun m => ?_⟩
  · rw [hGc, Finsupp.degree_single]
    show coeff _ (chartMap E A B (square E A B 1) m) = _
    simp only [chartMap, map_sum, coeff_smul, map_sub, coeff_X]
    have h2 : ∀ l', coeff (Finsupp.single l 1) (subst (square E A B 1) (normLevel E A l')) = 0 := fun l' =>
      order_nonlinearPart hE0 hE1 l' _ (order_approx_sub hE0 hE1 1) _ (by rw [Finsupp.degree_single]; norm_num)
    simp only [h2, sub_zero]
    rw [Finset.sum_eq_single l]
    · simp
    · intro b _ hb; rw [if_neg]; · simp
      intro h; exact hb (Finsupp.single_left_injective one_ne_zero h).symm
    · simp
  · ext K
    set j := K.degree
    have h1 := order_subst_sub (k := j + 1) (m := 1) hG0 (order_approx_sub hE0 hE1 (j + 1)) le_rfl
      (fun i => hGj j i) (E m)
      (fun J hJ hJ1 => absurd ((Finsupp.degree_eq_zero_iff J).1 (by omega)) hJ) K (by omega)
    rw [map_sub, sub_eq_zero] at h1
    rw [h1]
    have hE : E m = ∑ l, A m l • X l + normLevel E A m := by simp [normLevel]
    rw [hE, subst_linearPart (order_approx_sub hE0 hE1 (j + 1))]
    have hX : X m = ∑ l, A m l • square E A B (j + 2) l + subst (square E A B (j + 1)) (normLevel E A m) := by
      show X m = ∑ l, A m l • chartMap E A B (square E A B (j + 1)) l + _
      simp only [chartMap]
      rw [linearCombination_matrix hAB (fun l' => X l' - subst (square E A B (j + 1)) (normLevel E A l')) m]
      ring
    rw [hX, map_add, map_add, map_sum, map_sum, add_left_inj]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [coeff_smul, coeff_smul]
    have := approx_agree hE0 hE1 (B := B) j l K (by omega)
    rw [map_sub, sub_eq_zero] at this
    rw [this]

end

section
variable {τ : Type} {K : Type u} [NormedField K] [IsUltrametricDist K]
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves (IntegralityCondition)

lemma hasIntegralCoeffs_zero : IntegralityCondition (0 : MvPowerSeries τ K) := fun I => by simp

lemma hasIntegralCoeffs_one : IntegralityCondition (1 : MvPowerSeries τ K) := fun I => by
  classical
  rw [coeff_one]; split_ifs <;> simp

lemma hasIntegralCoeffs_X (i : τ) : IntegralityCondition (X i : MvPowerSeries τ K) := fun I => by
  classical
  rw [coeff_X]; split_ifs <;> simp

lemma hasIntegralCoeffs_add {f g : MvPowerSeries τ K} (hf : IntegralityCondition f) (hg : IntegralityCondition g) : IntegralityCondition (f + g) := fun I => by
  rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf I) (hg I))

lemma hasIntegralCoeffs_neg {f : MvPowerSeries τ K} (hf : IntegralityCondition f) : IntegralityCondition (-f) := fun I => by
  rw [map_neg, norm_neg]; exact hf I

lemma hasIntegralCoeffs_sub {f g : MvPowerSeries τ K} (hf : IntegralityCondition f) (hg : IntegralityCondition g) : IntegralityCondition (f - g) := by
  rw [sub_eq_add_neg]; exact hasIntegralCoeffs_add hf (hasIntegralCoeffs_neg hg)

lemma hasIntegralCoeffs_smul {a : K} (ha : ‖a‖ ≤ 1) {f : MvPowerSeries τ K} (hf : IntegralityCondition f) : IntegralityCondition (a • f) :=
  fun I => by rw [coeff_smul, norm_mul]; exact mul_le_one₀ ha (norm_nonneg _) (hf I)

lemma hasIntegralCoeffs_sum {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries τ K) (h : ∀ i ∈ s, IntegralityCondition (f i)) :
    IntegralityCondition (∑ i ∈ s, f i) := fun I => by
  rw [map_sum]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i hi => h i hi I

lemma hasIntegralCoeffs_mul {f g : MvPowerSeries τ K} (hf : IntegralityCondition f) (hg : IntegralityCondition g) : IntegralityCondition (f * g) := by
  classical
  intro J; rw [coeff_mul]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x _ => by
    rw [norm_mul]; exact mul_le_one₀ (hf _) (norm_nonneg _) (hg _)

lemma hasIntegralCoeffs_multiset_prod {ι : Type*} (a : ι → MvPowerSeries τ K) (ha : ∀ i, IntegralityCondition (a i))
    (s : Multiset ι) : IntegralityCondition (s.map a).prod := by
  induction s using Multiset.induction_on with
  | empty => simpa using hasIntegralCoeffs_one
  | cons i s ih => rw [Multiset.map_cons, Multiset.prod_cons]; exact hasIntegralCoeffs_mul (ha i) ih

lemma hasIntegralCoeffs_subst {σ : Type} [Finite σ] {a : σ → MvPowerSeries τ K} (ha1 : ∀ i, Order 1 (a i))
    (ha : ∀ i, IntegralityCondition (a i)) {f : MvPowerSeries σ K} (hf : IntegralityCondition f) : IntegralityCondition (subst a f) := by
  intro J
  have has := hasSubst_of_order_pos ha1
  rw [coeff_subst has, finsum_eq_sum _ (coeff_subst_finite has f J)]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun I _ => ?_
  rw [smul_eq_mul, norm_mul, prod_eq_multiset_prod]
  exact mul_le_one₀ (hf I) (norm_nonneg _) (hasIntegralCoeffs_multiset_prod a ha _ J)

variable {σ : Type} [Fintype σ] [DecidableEq σ]

lemma norm_det_le_one (M : Matrix σ σ K) (h : ∀ i j, ‖M i j‖ ≤ 1) : ‖M.det‖ ≤ 1 := by
  rw [Matrix.det_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun s _ => ?_
  rw [Units.smul_def, zsmul_eq_mul, norm_mul]
  refine mul_le_one₀ (IsUltrametricDist.norm_intCast_le_one K _) (norm_nonneg _) ?_
  rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => h _ _)

lemma norm_inv_le_one (M : Matrix σ σ K) (h : ∀ i j, ‖M i j‖ ≤ 1) (hd : ‖M.det‖ = 1) (i j : σ) :
    ‖M⁻¹ i j‖ ≤ 1 := by
  have hd0 : M.det ≠ 0 := by intro h0; rw [h0, norm_zero] at hd; exact zero_ne_one hd
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', norm_mul, norm_inv, hd,
    inv_one, one_mul, Matrix.adjugate_apply]
  refine norm_det_le_one _ fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]; split_ifs <;> simp
  · exact h _ _

lemma hasIntegralCoeffs_nonlinearPart {E : σ → MvPowerSeries σ K} {A : Matrix σ σ K} (hE : ∀ m, IntegralityCondition (E m))
    (hA : ∀ m l, ‖A m l‖ ≤ 1) (m : σ) : IntegralityCondition (normLevel E A m) :=
  hasIntegralCoeffs_sub (hE m) (hasIntegralCoeffs_sum _ _ fun l _ => hasIntegralCoeffs_smul (hA m l) (hasIntegralCoeffs_X l))

lemma hasIntegralCoeffs_approx {E : σ → MvPowerSeries σ K} {A B : Matrix σ σ K}
    (hE0 : ∀ m, constantCoeff (E m) = 0) (hE1 : ∀ m l, coeff (Finsupp.single l 1) (E m) = A m l)
    (hE : ∀ m, IntegralityCondition (E m)) (hB : ∀ m l, ‖B m l‖ ≤ 1) : ∀ k m, IntegralityCondition (square E A B k m)
  | 0, m => by simpa [square] using hasIntegralCoeffs_zero
  | k + 1, m => by
    have hA : ∀ m l, ‖A m l‖ ≤ 1 := fun m l => by rw [← hE1]; exact hE m _
    refine hasIntegralCoeffs_sum _ _ fun l _ => hasIntegralCoeffs_smul (hB m l) (hasIntegralCoeffs_sub (hasIntegralCoeffs_X l) ?_)
    exact hasIntegralCoeffs_subst (order_approx_sub hE0 hE1 k) (hasIntegralCoeffs_approx hE0 hE1 hE hB k) (hasIntegralCoeffs_nonlinearPart hE hA l)

lemma hasIntegralCoeffs_inverse {E : σ → MvPowerSeries σ K} {A B : Matrix σ σ K}
    (hE0 : ∀ m, constantCoeff (E m) = 0) (hE1 : ∀ m l, coeff (Finsupp.single l 1) (E m) = A m l)
    (hE : ∀ m, IntegralityCondition (E m)) (hB : ∀ m l, ‖B m l‖ ≤ 1) (m : σ) : IntegralityCondition (groupInvariant E A B m) :=
  fun K => by rw [coeff_inverse]; exact hasIntegralCoeffs_approx hE0 hE1 hE hB (K.degree + 1) m K

end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.HullPoints.FormalInverse
