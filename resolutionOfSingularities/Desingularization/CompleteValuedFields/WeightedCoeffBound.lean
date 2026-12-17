import Desingularization.CompleteValuedFields.CoeffEqOnBox

universe u
namespace Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm
open MvPowerSeries

variable {P : Type u} [NormedField P] [IsUltrametricDist P] {n : ℕ}

lemma norm_sum_le_of_forall_norm_le {ι : Type*} (s : Finset ι) (f : ι → P) {C : ℝ} (hC : 0 ≤ C) (h : ∀ i ∈ s, ‖f i‖ ≤ C) :
    ‖∑ i ∈ s, f i‖ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma norm_finsum_le_of_forall_norm_le {ι : Type*} (f : ι → P) {C : ℝ} (hC : 0 ≤ C) (h : ∀ i, ‖f i‖ ≤ C) :
    ‖finsum f‖ ≤ C := by
  by_cases hf : (Function.support f).Finite
  · rw [finsum_eq_sum f hf]; exact norm_sum_le_of_forall_norm_le _ _ hC fun i _ => h i
  · rw [finsum_of_infinite_support hf]; simpa using hC

def HasWeightedCoeffBound (f : MvPowerSeries (Fin n) P) (α ρ : ℝ) (K : Fin n →₀ ℕ) : Prop :=
  ∀ K' ≤ K, ‖coeff K' f‖ ≤ α * ρ ^ K'.degree

lemma HasWeightedCoeffBound.mul {f g : MvPowerSeries (Fin n) P} {α β ρ : ℝ} {K : Fin n →₀ ℕ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hρ : 0 ≤ ρ) (hf : HasWeightedCoeffBound f α ρ K) (hg : HasWeightedCoeffBound g β ρ K) : HasWeightedCoeffBound (f * g) (α * β) ρ K := by
  intro K' hK'
  rw [coeff_mul]
  refine norm_sum_le_of_forall_norm_le _ _ (by positivity) fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have h1 : x.1 ≤ K := le_trans (by rw [← hx]; exact le_self_add) hK'
  have h2 : x.2 ≤ K := le_trans (by rw [← hx]; exact le_add_self) hK'
  rw [norm_mul, ← hx, map_add, pow_add]
  calc ‖coeff x.1 f‖ * ‖coeff x.2 g‖ ≤ (α * ρ ^ x.1.degree) * (β * ρ ^ x.2.degree) :=
        mul_le_mul (hf _ h1) (hg _ h2) (norm_nonneg _) (by positivity)
    _ = α * β * (ρ ^ x.1.degree * ρ ^ x.2.degree) := by ring

lemma HasWeightedCoeffBound.one {ρ : ℝ} (hρ : 0 ≤ ρ) (K : Fin n →₀ ℕ) : HasWeightedCoeffBound (1 : MvPowerSeries (Fin n) P) 1 ρ K := by
  classical
  intro K' _
  rw [coeff_one]
  split_ifs with h
  · subst h; simp
  · simp only [norm_zero, one_mul]; positivity

lemma HasWeightedCoeffBound.prod {ι : Type*} (s : Finset ι) {f : ι → MvPowerSeries (Fin n) P} {α : ι → ℝ} {ρ : ℝ}
    {K : Fin n →₀ ℕ} (hα : ∀ i, 0 ≤ α i) (hρ : 0 ≤ ρ) (h : ∀ i ∈ s, HasWeightedCoeffBound (f i) (α i) ρ K) :
    HasWeightedCoeffBound (∏ i ∈ s, f i) (∏ i ∈ s, α i) ρ K := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasWeightedCoeffBound.one hρ K
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact HasWeightedCoeffBound.mul (hα a) (Finset.prod_nonneg fun i _ => hα i) hρ (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma HasWeightedCoeffBound.pow {f : MvPowerSeries (Fin n) P} {α ρ : ℝ} {K : Fin n →₀ ℕ} (hα : 0 ≤ α) (hρ : 0 ≤ ρ)
    (h : HasWeightedCoeffBound f α ρ K) (e : ℕ) : HasWeightedCoeffBound (f ^ e) (α ^ e) ρ K := by
  have := HasWeightedCoeffBound.prod (Finset.range e) (f := fun _ => f) (α := fun _ => α) (fun _ => hα) hρ
    (fun _ _ => h)
  simpa using this

lemma degree_lt_of_le_of_ne {K' K : Fin n →₀ ℕ} (h : K' ≤ K) (hne : K' ≠ K) : K'.degree < K.degree := by
  obtain ⟨d, rfl⟩ : ∃ d, K = K' + d := ⟨K - K', (add_tsub_cancel_of_le h).symm⟩
  rw [map_add]
  have : d ≠ 0 := by rintro rfl; simp at hne
  have := (Finsupp.degree_eq_zero_iff d).not.2 this
  omega

lemma norm_coeff_prod_pow_le {D : Fin n → MvPowerSeries (Fin n) P} (hD0 : ∀ i, constantCoeff (D i) = 0)
    {α ρ : ℝ} (hα : 0 ≤ α) (hρ : 0 ≤ ρ) (K : Fin n →₀ ℕ)
    (hK : ∀ K' ≤ K, K' ≠ K → ∀ i, ‖coeff K' (D i)‖ ≤ α * ρ ^ K'.degree)
    (J : Fin n →₀ ℕ) (hJ : 2 ≤ J.degree) :
    ‖coeff K (∏ i, D i ^ J i)‖ ≤ α ^ J.degree * ρ ^ K.degree := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, J a ≠ 0 := by
    by_contra h; push Not at h
    have : J = 0 := Finsupp.ext h
    subst this; simp at hJ
  set J' := J - Finsupp.single a 1
  have hle : Finsupp.single a 1 ≤ J := by
    intro i; by_cases h : i = a
    · subst h; simp; omega
    · simp [Finsupp.single_apply, Ne.symm h]
  have hJJ : J = J' + Finsupp.single a 1 := (tsub_add_cancel_of_le hle).symm
  have hdeg : J.degree = J'.degree + 1 := by rw [hJJ, map_add, Finsupp.degree_single]
  have hprod : ∏ i, D i ^ J i = D a * ∏ i, D i ^ J' i := by
    conv_lhs => rw [hJJ]
    simp only [Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]
    rw [mul_comm]; congr 1
    rw [Finset.prod_eq_single a]
    · simp
    · intro b _ hb; simp [Finsupp.single_apply, Ne.symm hb]
    · simp
  obtain ⟨b, hb⟩ : ∃ b, J' b ≠ 0 := by
    by_contra h; push Not at h
    have : J' = 0 := Finsupp.ext h
    rw [this] at hdeg; simp at hdeg; omega
  have hQ0 : constantCoeff (∏ i, D i ^ J' i) = 0 := by
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ b) (by rw [map_pow, hD0 b, zero_pow hb])
  rw [hprod, coeff_mul]
  refine norm_sum_le_of_forall_norm_le _ _ (by positivity) fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  by_cases hx1 : x.1 = 0
  · rw [hx1, coeff_zero_eq_constantCoeff_apply, hD0, zero_mul, norm_zero]; positivity
  by_cases hx2 : x.2 = 0
  · rw [hx2, coeff_zero_eq_constantCoeff_apply, hQ0, mul_zero, norm_zero]; positivity
  have h1 : x.1 ≤ K := by rw [← hx]; exact le_self_add
  have h2 : x.2 ≤ K := by rw [← hx]; exact le_add_self
  have h1n : x.1 ≠ K := fun h => hx2 (by rw [h] at hx; exact (add_eq_left.1 hx))
  have h2n : x.2 ≠ K := fun h => hx1 (by rw [h] at hx; exact (add_eq_right.1 hx))
  have hWQ : HasWeightedCoeffBound (∏ i, D i ^ J' i) (∏ i : Fin n, α ^ J' i) ρ x.2 :=
    HasWeightedCoeffBound.prod _ (fun _ => pow_nonneg hα _) hρ fun i _ =>
      HasWeightedCoeffBound.pow hα hρ (fun K'' hK'' => hK K'' (le_trans hK'' h2) (fun h => h2n (le_antisymm h2
        (h ▸ hK''))) i) _
  rw [Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum] at hWQ
  rw [norm_mul, hdeg, ← hx, map_add]
  calc ‖coeff x.1 (D a)‖ * ‖coeff x.2 (∏ i, D i ^ J' i)‖
      ≤ (α * ρ ^ x.1.degree) * (α ^ J'.degree * ρ ^ x.2.degree) :=
        mul_le_mul (hK _ h1 h1n a) (hWQ _ le_rfl) (norm_nonneg _) (by positivity)
    _ = α ^ (J'.degree + 1) * ρ ^ (x.1.degree + x.2.degree) := by ring

section
variable {p : ℕ} [Fact p.Prime] [CharP P p]

lemma isInBox_single {N : ℕ} (hN : 1 ≤ N) (l : Fin n) : IsInBox p N (Finsupp.single l 1) := by
  intro i
  have h2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have : p ≤ p ^ N := by simpa using Nat.pow_le_pow_right (by omega) hN
  have : (Finsupp.single l 1 : Fin n →₀ ℕ) i ≤ 1 := by
    by_cases h : i = l
    · subst h; simp
    · simp [Finsupp.single_apply, Ne.symm h]
  omega

lemma coeff_X_of_two_le_degree {K : Fin n →₀ ℕ} (hK : 2 ≤ K.degree) (m : Fin n) :
    coeff K (X m : MvPowerSeries (Fin n) P) = 0 := by
  classical
  rw [coeff_X, if_neg]
  rintro rfl; simp at hK

theorem norm_coeff_inverse_le_of_coeffEqOnBox_subst {N : ℕ} (hN : 1 ≤ N) (F D : Fin n → MvPowerSeries (Fin n) P)
    (hF0 : ∀ m, constantCoeff (F m) = 0) (hD0 : ∀ i, constantCoeff (D i) = 0)
    {β : ℝ} (hβ : 1 ≤ β) (hF : ∀ m J, J ≠ 0 → ‖coeff J (F m)‖ ≤ β ^ J.degree)
    (hDl : ∀ i l, ‖coeff (Finsupp.single l 1) (D i)‖ ≤ 1)
    (hX : ∀ m, CoeffEqOnBox p N (X m) (subst D (F m))) :
    ∀ K, IsInBox p N K → ∀ i, ‖coeff K (D i)‖ * β ^ 2 ≤ (β ^ 2) ^ K.degree := by
  classical
  set M : Matrix (Fin n) (Fin n) P := fun m l => coeff (Finsupp.single l 1) (F m)
  set L : Matrix (Fin n) (Fin n) P := fun i l => coeff (Finsupp.single l 1) (D i)
  have hE1 : ∀ m l, coeff (Finsupp.single l 1) (F m) = M m l := fun _ _ => rfl
  have hdec : ∀ m, subst D (F m) = ∑ j, M m j • D j + subst D (nonlinearPart F M m) := by
    intro m
    have : F m = ∑ l, M m l • X l + nonlinearPart F M m := by simp [nonlinearPart]
    conv_lhs => rw [this]
    exact subst_sum_smul_X_add hD0 _ _
  have hnl2 : ∀ m, VanishesBelowDegree 2 (subst D (nonlinearPart F M m)) := fun m => vanishesBelowDegree_two_subst_nonlinearPart hF0 hE1 m D hD0
  have hML : M * L = 1 := by
    ext m l
    have := hX m (Finsupp.single l 1) (isInBox_single hN l)
    rw [hdec, map_add, map_sum, hnl2 m _ (by rw [Finsupp.degree_single]; norm_num), add_zero,
      coeff_X] at this
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [coeff_smul, smul_eq_mul] at this
    rw [← this]
    by_cases h : m = l
    · subst h; simp
    · rw [if_neg, if_neg h]
      intro h'; exact h (Finsupp.single_left_injective one_ne_zero h').symm
  have hLM : L * M = 1 := mul_eq_one_comm.1 hML
  have hnlb : ∀ m J, ‖coeff J (nonlinearPart F M m)‖ ≤ if J.degree < 2 then 0 else β ^ J.degree := by
    intro m J
    split_ifs with hJ
    · by_cases hJ0 : J = 0
      · subst hJ0; rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_nonlinearPart hF0 hE1]; simp
      · rw [coeff_nonlinearPart_of_degree_lt_two hF0 hE1 m J hJ0 hJ, norm_zero]
    · have hJ0 : J ≠ 0 := by rintro rfl; simp at hJ
      have : coeff J (nonlinearPart F M m) = coeff J (F m) := by
        simp only [nonlinearPart, map_sub, map_sum, coeff_smul, coeff_X_of_two_le_degree (K := J) (by omega), smul_zero, mul_zero,
          Finset.sum_const_zero, sub_zero]
      rw [this]; exact hF m J hJ0
  have hβ0 : 0 < β := by linarith
  intro K
  induction h : K.degree using Nat.strong_induction_on generalizing K with
  | _ d ih =>
  intro hK i
  by_cases hK0 : d = 0
  · have : K = 0 := (Finsupp.degree_eq_zero_iff K).1 (h ▸ hK0)
    subst this; rw [coeff_zero_eq_constantCoeff_apply, hD0, hK0]; simp
  by_cases hK1 : d = 1
  · obtain ⟨l, rfl⟩ := eq_single_of_degree_eq_one K (h ▸ hK1)
    rw [hK1, pow_one]
    exact mul_le_of_le_one_left (by positivity) (hDl i l)
  have hd2 : 2 ≤ d := by omega
  set α : ℝ := (β ^ 2)⁻¹
  have hα0 : 0 ≤ α := by positivity
  have hIH : ∀ K' ≤ K, K' ≠ K → ∀ j, ‖coeff K' (D j)‖ ≤ α * (β ^ 2) ^ K'.degree := by
    intro K' hK' hne j
    have hlt := degree_lt_of_le_of_ne hK' hne
    have := ih K'.degree (h ▸ hlt) K' rfl (hK.of_le hK') j
    rw [show α * (β ^ 2) ^ K'.degree = (β ^ 2) ^ K'.degree / β ^ 2 by simp [α, div_eq_inv_mul]]
    rwa [le_div_iff₀ (by positivity)]
  have hsub : ∀ m, ‖coeff K (subst D (nonlinearPart F M m))‖ ≤ α * (β ^ 2) ^ d := by
    intro m
    rw [coeff_subst (hasSubst_of_constantCoeff_eq_zero hD0)]
    refine norm_finsum_le_of_forall_norm_le _ (by positivity) fun J => ?_
    rw [finsupp_prod_pow_eq_prod, smul_eq_mul, norm_mul]
    have hb := hnlb m J
    split_ifs at hb with hJ
    · rw [norm_le_zero_iff.1 hb, norm_zero, zero_mul]; positivity
    · have hP := norm_coeff_prod_pow_le hD0 hα0 (by positivity) K hIH J (by omega)
      rw [h] at hP
      calc ‖coeff J (nonlinearPart F M m)‖ * ‖coeff K (∏ i, D i ^ J i)‖
          ≤ β ^ J.degree * (α ^ J.degree * (β ^ 2) ^ d) :=
            mul_le_mul hb hP (norm_nonneg _) (by positivity)
        _ = (β * α) ^ J.degree * (β ^ 2) ^ d := by ring
        _ ≤ α * (β ^ 2) ^ d := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hba : β * α = β⁻¹ := by simp only [α]; field_simp
            rw [hba]
            have : α = β⁻¹ ^ 2 := by simp [α, inv_pow]
            rw [this]
            exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hβ) (by omega)
  have hkey : ∀ m, ∑ j, M m j * coeff K (D j) = -coeff K (subst D (nonlinearPart F M m)) := by
    intro m
    have := hX m K hK
    rw [coeff_X_of_two_le_degree (by omega), hdec, map_add, map_sum] at this
    simp only [coeff_smul, smul_eq_mul] at this
    exact eq_neg_of_add_eq_zero_left this.symm
  have hDi : coeff K (D i) = -∑ m, L i m * coeff K (subst D (nonlinearPart F M m)) := by
    have : coeff K (D i) = ∑ m, L i m * ∑ j, M m j * coeff K (D j) := by
      simp only [Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul]
      have : ∀ j, ∑ m, L i m * M m j = (L * M) i j := fun j => (Matrix.mul_apply).symm
      simp only [this, hLM, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
    rw [this]
    simp only [hkey, mul_neg, Finset.sum_neg_distrib]
  rw [hDi, norm_neg]
  have : ‖∑ m, L i m * coeff K (subst D (nonlinearPart F M m))‖ ≤ α * (β ^ 2) ^ d :=
    norm_sum_le_of_forall_norm_le _ _ (by positivity) fun m _ => by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hDl i m)).trans (hsub m)
  calc ‖∑ m, L i m * coeff K (subst D (nonlinearPart F M m))‖ * β ^ 2 ≤ α * (β ^ 2) ^ d * β ^ 2 :=
        mul_le_mul_of_nonneg_right this (by positivity)
    _ = (β ^ 2) ^ d := by simp only [α]; field_simp

end

end Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm
