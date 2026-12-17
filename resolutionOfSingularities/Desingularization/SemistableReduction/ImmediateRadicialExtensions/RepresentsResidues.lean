import Desingularization.SemistableReduction.ImmediateRadicialExtensions.ResidueFunctionField
open scoped NNReal
open MvPolynomial

set_option synthInstance.maxHeartbeats 200000

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.GaussNormPoints

variable {M : Type u} [NormedField M] [IsUltrametricDist M] {K' : Subfield M} {e : ℕ} {s : Fin e → M}

lemma norm_sub_le_max (a b : M) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (by rw [norm_neg])

lemma norm_sum_lt_one {ι : Type*} (S : Finset ι) (f : ι → M) (hf : ∀ i ∈ S, ‖f i‖ < 1) :
    ‖∑ i ∈ S, f i‖ < 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt (hf i (Finset.mem_insert_self i S)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)))

lemma exists_common_denominator {r : ℕ} (σ : Fin r → M) (hσ : ∀ i, IsUnitDenominatorFraction K' s (σ i)) :
    ∃ (a : Fin r → MvPolynomial (Fin e) K') (h : MvPolynomial (Fin e) K'),
      ‖aeval s h‖ = 1 ∧ ∀ i, σ i = aeval s (a i) / aeval s h := by
  classical
  choose a h hh hσ using hσ
  have hP : ∀ T : Finset (Fin r), ‖aeval s (∏ j ∈ T, h j)‖ = 1 := by
    intro T; rw [map_prod, norm_prod]; exact Finset.prod_eq_one (fun j _ => hh j)
  refine ⟨fun i => a i * ∏ j ∈ Finset.univ.erase i, h j, ∏ j, h j, hP _, fun i => ?_⟩
  rw [hσ i, ← Finset.mul_prod_erase Finset.univ h (Finset.mem_univ i), map_mul, map_mul,
    mul_div_mul_right _ _ (aeval_ne_zero_of_norm_eq_one (hP _))]

variable {r : ℕ} {K1 : Subfield M} {β : Fin r → M}

lemma norm_aeval_le_norm_sum_mul_aeval (hβ : IsDenseOrthonormalFamily K' K1 s β) (H : IsGaussNormPoint K' s) (a : Fin r → MvPolynomial (Fin e) K')
    (i : Fin r) : ‖aeval s (a i)‖ ≤ ‖∑ i', β i' * aeval s (a i')‖ :=
  norm_aeval_le_of_norm_coeff_le K' s H.hs1 (a i) (norm_nonneg _) (fun I => hβ.2.1 a i I)

lemma norm_le_norm_sum_of_isUnitDenominatorFraction (hβ : IsDenseOrthonormalFamily K' K1 s β) (H : IsGaussNormPoint K' s) (σ : Fin r → M) (hσ : ∀ i, IsUnitDenominatorFraction K' s (σ i))
    (i : Fin r) : ‖σ i‖ ≤ ‖∑ i', β i' * σ i'‖ := by
  obtain ⟨a, h, hh, ha⟩ := exists_common_denominator σ hσ
  have : ∑ i', β i' * σ i' = (∑ i', β i' * aeval s (a i')) / aeval s h := by
    rw [Finset.sum_div]; congr 1; ext i'; rw [ha i', mul_div_assoc]
  rw [this, ha i, norm_div, norm_div, hh, div_one, div_one]
  exact norm_aeval_le_norm_sum_mul_aeval hβ H a i

lemma IsIntegralUnitDenominatorFraction.isUnitDenominatorFraction {x : M} (hx : IsIntegralUnitDenominatorFraction K' s x) : IsUnitDenominatorFraction K' s x := by
  obtain ⟨a, h, -, hh, rfl⟩ := hx; exact ⟨a, h, hh, rfl⟩

lemma IsGaussNormPoint.isIntegralUnitDenominatorFraction_of_norm_le_one (H : IsGaussNormPoint K' s) {x : M} (hx : IsUnitDenominatorFraction K' s x) (h1 : ‖x‖ ≤ 1) : IsIntegralUnitDenominatorFraction K' s x := by
  obtain ⟨a, h, hh, rfl⟩ := hx
  refine ⟨a, h, H.hasIntegralCoeffs_of_norm_aeval_le_one a ?_, hh, rfl⟩
  rw [norm_div, hh, div_one] at h1; exact h1

variable (K' s β) in
def RepresentsResidues (x : M) (y : Fin r → ResidueFunctionField K' e) : Prop :=
  ∃ σ : Fin r → M, (∀ i, IsIntegralUnitDenominatorFraction K' s (σ i) ∧ reduceFraction K' s (σ i) = y i) ∧ ‖x - ∑ i, β i * σ i‖ < 1

lemma representsResidues_sum_mul_reduceFraction {σ : Fin r → M} (hσ : ∀ i, IsIntegralUnitDenominatorFraction K' s (σ i)) :
    RepresentsResidues K' s β (∑ i, β i * σ i) (fun i => reduceFraction K' s (σ i)) :=
  ⟨σ, fun i => ⟨hσ i, rfl⟩, by simp⟩

lemma representsResidues_of_norm_sub_lt_one {x x' : M} {y : Fin r → ResidueFunctionField K' e} (hx : RepresentsResidues K' s β x y) (h : ‖x' - x‖ < 1) :
    RepresentsResidues K' s β x' y := by
  obtain ⟨σ, hσ, hn⟩ := hx
  refine ⟨σ, hσ, ?_⟩
  rw [show x' - ∑ i, β i * σ i = (x' - x) + (x - ∑ i, β i * σ i) by ring]
  exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h hn)

lemma IsGaussNormPoint.representsResidues_zero_of_norm_lt_one (H : IsGaussNormPoint K' s) {x : M} (hx : ‖x‖ < 1) : RepresentsResidues K' s β x 0 :=
  ⟨0, fun _ => ⟨H.reduceFraction_zero.1, H.reduceFraction_zero.2⟩, by simpa using hx⟩

set_option maxHeartbeats 600000 in
lemma IsGaussNormPoint.representsResidues_add (H : IsGaussNormPoint K' s) {x x' : M} {y y' : Fin r → ResidueFunctionField K' e} (hx : RepresentsResidues K' s β x y)
    (hx' : RepresentsResidues K' s β x' y') : RepresentsResidues K' s β (x + x') (y + y') := by
  obtain ⟨σ, hσ, hn⟩ := hx; obtain ⟨σ', hσ', hn'⟩ := hx'
  refine ⟨σ + σ', fun i => ?_, ?_⟩
  · have := H.reduceFraction_add (hσ i).1 (hσ' i).1
    exact ⟨this.1, by rw [Pi.add_apply, this.2, (hσ i).2, (hσ' i).2, Pi.add_apply]⟩
  · have : x + x' - ∑ i, β i * (σ + σ') i = (x - ∑ i, β i * σ i) + (x' - ∑ i, β i * σ' i) := by
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
    rw [this]; exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hn hn')

lemma IsGaussNormPoint.representsResidues_sum (H : IsGaussNormPoint K' s) {ι : Type*} (S : Finset ι) (f : ι → M) (g : ι → Fin r → ResidueFunctionField K' e)
    (hf : ∀ k ∈ S, RepresentsResidues K' s β (f k) (g k)) : RepresentsResidues K' s β (∑ k ∈ S, f k) (∑ k ∈ S, g k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using H.representsResidues_zero_of_norm_lt_one (β := β) (x := 0) (by simp)
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact H.representsResidues_add (hf i (Finset.mem_insert_self i S))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma IsGaussNormPoint.representsResidues_mul_left (H : IsGaussNormPoint K' s) {c x : M} {y : Fin r → ResidueFunctionField K' e}
    (hc : IsIntegralUnitDenominatorFraction K' s c) (hx : RepresentsResidues K' s β x y) :
    RepresentsResidues K' s β (c * x) (fun i => reduceFraction K' s c * y i) := by
  obtain ⟨σ, hσ, hn⟩ := hx
  refine ⟨fun i => c * σ i, fun i => ?_, ?_⟩
  · have := H.reduceFraction_mul hc (hσ i).1
    exact ⟨this.1, by rw [this.2, (hσ i).2]⟩
  · have : c * x - ∑ i, β i * (c * σ i) = c * (x - ∑ i, β i * σ i) := by
      rw [mul_sub, Finset.mul_sum]; congr 1; apply Finset.sum_congr rfl; intro i _; ring
    rw [this, norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (H.norm_le_one_of_isIntegralUnitDenominatorFraction hc)) hn

lemma IsGaussNormPoint.representsResidues_unique (H : IsGaussNormPoint K' s) (hβ : IsDenseOrthonormalFamily K' K1 s β) {x : M} {y y' : Fin r → ResidueFunctionField K' e}
    (hx : RepresentsResidues K' s β x y) (hx' : RepresentsResidues K' s β x y') : y = y' := by
  obtain ⟨σ, hσ, hn⟩ := hx; obtain ⟨σ', hσ', hn'⟩ := hx'
  have hd : ∀ i, IsIntegralUnitDenominatorFraction K' s (σ i - σ' i) := fun i => (H.reduceFraction_sub (hσ i).1 (hσ' i).1).1
  have hsum : ‖∑ i, β i * (σ i - σ' i)‖ < 1 := by
    have : ∑ i, β i * (σ i - σ' i) = (x - ∑ i, β i * σ' i) - (x - ∑ i, β i * σ i) := by
      simp only [mul_sub, Finset.sum_sub_distrib]; ring
    rw [this]
    exact lt_of_le_of_lt (norm_sub_le_max _ _) (max_lt hn' hn)
  funext i
  have h1 := lt_of_le_of_lt (norm_le_norm_sum_of_isUnitDenominatorFraction hβ H (fun i => σ i - σ' i) (fun i => (hd i).isUnitDenominatorFraction) i) hsum
  have h2 := (H.reduceFraction_eq_zero_iff (hd i)).2 h1
  rw [(H.reduceFraction_sub (hσ i).1 (hσ' i).1).2, sub_eq_zero, (hσ i).2, (hσ' i).2] at h2
  exact h2

lemma IsGaussNormPoint.norm_sub_lt_one_of_representsResidues (H : IsGaussNormPoint K' s) (hβ : IsDenseOrthonormalFamily K' K1 s β) {x x' : M} {y : Fin r → ResidueFunctionField K' e}
    (hx : RepresentsResidues K' s β x y) (hx' : RepresentsResidues K' s β x' y) : ‖x - x'‖ < 1 := by
  obtain ⟨σ, hσ, hn⟩ := hx; obtain ⟨σ', hσ', hn'⟩ := hx'
  have hd : ∀ i, IsIntegralUnitDenominatorFraction K' s (σ i - σ' i) := fun i => (H.reduceFraction_sub (hσ i).1 (hσ' i).1).1
  have hz : ∀ i, ‖σ i - σ' i‖ < 1 := fun i => by
    rw [← H.reduceFraction_eq_zero_iff (hd i), (H.reduceFraction_sub (hσ i).1 (hσ' i).1).2, (hσ i).2, (hσ' i).2, sub_self]
  have hs : ‖∑ i, β i * (σ i - σ' i)‖ < 1 := by
    apply norm_sum_lt_one; intro i _; rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hβ.1 i).2) (hz i)
  have : x - x' = (x - ∑ i, β i * σ i) - (x' - ∑ i, β i * σ' i) + ∑ i, β i * (σ i - σ' i) := by
    simp only [mul_sub, Finset.sum_sub_distrib]; ring
  rw [this]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ hs)
  exact lt_of_le_of_lt (norm_sub_le_max _ _) (max_lt hn hn')

lemma IsGaussNormPoint.representsResidues_zero_iff (H : IsGaussNormPoint K' s) (hβ : IsDenseOrthonormalFamily K' K1 s β) {x : M} :
    RepresentsResidues K' s β x 0 ↔ ‖x‖ < 1 := by
  constructor
  · intro hx
    have := H.norm_sub_lt_one_of_representsResidues hβ hx (H.representsResidues_zero_of_norm_lt_one (β := β) (x := 0) (by simp))
    simpa using this
  · exact H.representsResidues_zero_of_norm_lt_one

lemma IsGaussNormPoint.exists_representsResidues_of_mem_of_norm_le_one (H : IsGaussNormPoint K' s) (hβ : IsDenseOrthonormalFamily K' K1 s β) {x : M} (hx : x ∈ K1)
    (h1 : ‖x‖ ≤ 1) : ∃ y, RepresentsResidues K' s β x y := by
  obtain ⟨a, h, hh, hn⟩ := hβ.2.2 x hx 1 one_pos
  set σ : Fin r → M := fun i => aeval s (a i) / aeval s h with hσd
  have hsum : ∑ i, β i * aeval s (a i) / aeval s h = ∑ i, β i * σ i := by
    apply Finset.sum_congr rfl; intro i _; rw [hσd, mul_div_assoc]
  rw [hsum] at hn
  have hK : ∀ i, IsUnitDenominatorFraction K' s (σ i) := fun i => ⟨a i, h, hh, rfl⟩
  have hS : ‖∑ i, β i * σ i‖ ≤ 1 := by
    rw [show ∑ i, β i * σ i = x - (x - ∑ i, β i * σ i) by ring]
    exact (norm_sub_le_max _ _).trans (max_le h1 hn.le)
  have hI : ∀ i, IsIntegralUnitDenominatorFraction K' s (σ i) := fun i => H.isIntegralUnitDenominatorFraction_of_norm_le_one (hK i) ((norm_le_norm_sum_of_isUnitDenominatorFraction hβ H σ hK i).trans hS)
  exact ⟨_, σ, fun i => ⟨hI i, rfl⟩, hn⟩

lemma IsGaussNormPoint.exists_representsResidues_of_norm_le_one (H : IsGaussNormPoint K' s) (hβ : IsDenseOrthonormalFamily K' K1 s β)
    (himm : ∀ x : M, x ≠ 0 → ∃ c ∈ K1, ‖x - c‖ < ‖x‖) {x : M} (h1 : ‖x‖ ≤ 1) :
    ∃ y, RepresentsResidues K' s β x y := by
  by_cases h0 : x = 0
  · exact ⟨0, H.representsResidues_zero_of_norm_lt_one (by rw [h0, norm_zero]; exact one_pos)⟩
  obtain ⟨c, hc, hlt⟩ := himm x h0
  have hc1 : ‖c‖ ≤ 1 := by
    rw [show c = x - (x - c) by ring]
    exact (norm_sub_le_max _ _).trans (max_le h1 (hlt.le.trans h1))
  obtain ⟨y, hy⟩ := H.exists_representsResidues_of_mem_of_norm_le_one hβ hc hc1
  exact ⟨y, representsResidues_of_norm_sub_lt_one hy (lt_of_lt_of_le hlt h1)⟩

end Desingularization.SemistableReduction.AlgClosedValuedFields.GaussNormPoints
