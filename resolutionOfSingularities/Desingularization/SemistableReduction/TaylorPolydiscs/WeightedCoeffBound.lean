import Desingularization.SemistableReduction.TaylorPolydiscs.NewtonFormalInverse
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.NewtonIteration

section
variable {τ : Type} {K : Type u} [NormedField K] [IsUltrametricDist K]

def WeightedCoeffBound (γ C : ℝ) (g : MvPowerSeries τ K) : Prop := ∀ J, ‖coeff J g‖ * γ ^ (2 * J.degree) ≤ C

variable {γ C D : ℝ} {g h : MvPowerSeries τ K}

lemma weightedCoeffBound_zero (hC : 0 ≤ C) : WeightedCoeffBound γ C (0 : MvPowerSeries τ K) := fun J => by simp [hC]

lemma WeightedCoeffBound.add (hγ : 0 ≤ γ) (hg : WeightedCoeffBound γ C g) (hh : WeightedCoeffBound γ C h) : WeightedCoeffBound γ C (g + h) := fun J => by
  rw [map_add]
  calc ‖coeff J g + coeff J h‖ * γ ^ (2 * J.degree)
      ≤ max ‖coeff J g‖ ‖coeff J h‖ * γ ^ (2 * J.degree) :=
        mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) (pow_nonneg hγ _)
    _ = max (‖coeff J g‖ * γ ^ (2 * J.degree)) (‖coeff J h‖ * γ ^ (2 * J.degree)) :=
        max_mul_of_nonneg _ _ (pow_nonneg hγ _)
    _ ≤ C := max_le (hg J) (hh J)

lemma WeightedCoeffBound.neg (hg : WeightedCoeffBound γ C g) : WeightedCoeffBound γ C (-g) := fun J => by rw [map_neg, norm_neg]; exact hg J

lemma WeightedCoeffBound.sub (hγ : 0 ≤ γ) (hg : WeightedCoeffBound γ C g) (hh : WeightedCoeffBound γ C h) : WeightedCoeffBound γ C (g - h) := by
  rw [sub_eq_add_neg]; exact hg.add hγ hh.neg

lemma WeightedCoeffBound.mono (hg : WeightedCoeffBound γ C g) (hCD : C ≤ D) : WeightedCoeffBound γ D g := fun J => (hg J).trans hCD

lemma WeightedCoeffBound.smul (a : K) (hg : WeightedCoeffBound γ C g) : WeightedCoeffBound γ (‖a‖ * C) (a • g) := fun J => by
  rw [coeff_smul, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hg J) (norm_nonneg _)

lemma weightedCoeffBound_sum (hγ : 0 ≤ γ) (hC : 0 ≤ C) {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries τ K)
    (h : ∀ i ∈ s, WeightedCoeffBound γ C (f i)) : WeightedCoeffBound γ C (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using weightedCoeffBound_zero hC
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add hγ (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma WeightedCoeffBound.mul (hγ : 0 ≤ γ) (hg : WeightedCoeffBound γ C g) (hh : WeightedCoeffBound γ D h) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    WeightedCoeffBound γ (C * D) (g * h) := fun J => by
  classical
  rw [coeff_mul]
  calc _ ≤ (C * D / γ ^ (2 * J.degree)) * γ ^ (2 * J.degree) := by
        rcases (pow_nonneg hγ (2 * J.degree)).eq_or_lt with h0 | hpos
        · rw [← h0]; simp
        refine mul_le_mul_of_nonneg_right ?_ hpos.le
        refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
          (div_nonneg (mul_nonneg hC hD) hpos.le) fun x hx => ?_
        have hx' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
        have hdeg : x.1.degree + x.2.degree = J.degree := by rw [← map_add, hx']
        rw [le_div_iff₀ hpos, norm_mul, ← hdeg, mul_add, pow_add]
        calc ‖coeff x.1 g‖ * ‖coeff x.2 h‖ * (γ ^ (2 * x.1.degree) * γ ^ (2 * x.2.degree))
            = (‖coeff x.1 g‖ * γ ^ (2 * x.1.degree)) * (‖coeff x.2 h‖ * γ ^ (2 * x.2.degree)) := by
              ring
          _ ≤ C * D := mul_le_mul (hg _) (hh _) (mul_nonneg (norm_nonneg _) (pow_nonneg hγ _)) hC
    _ ≤ C * D := by
        rcases (pow_nonneg hγ (2 * J.degree)).eq_or_lt with h0 | hpos
        · rw [← h0]; simp [mul_nonneg hC hD]
        rw [div_mul_cancel₀ _ hpos.ne']

lemma weightedCoeffBound_one : WeightedCoeffBound γ 1 (1 : MvPowerSeries τ K) := fun J => by
  classical
  rw [coeff_one]
  split_ifs with h
  · subst h; simp
  · simp

lemma weightedCoeffBound_X (hγ : 0 ≤ γ) (l : τ) : WeightedCoeffBound γ (γ ^ 2) (X l : MvPowerSeries τ K) := fun J => by
  classical
  rw [coeff_X]
  split_ifs with h
  · subst h; simp
  · simp [pow_nonneg hγ]

lemma weightedCoeffBound_multiset_prod (hγ : 0 ≤ γ) {ι : Type*} (a : ι → MvPowerSeries τ K) (ha : ∀ i, WeightedCoeffBound γ γ (a i))
    (s : Multiset ι) : WeightedCoeffBound γ (γ ^ Multiset.card s) (s.map a).prod := by
  induction s using Multiset.induction_on with
  | empty => simpa using weightedCoeffBound_one
  | cons i s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ, mul_comm (γ ^ _)]
    exact (ha i).mul hγ ih hγ (pow_nonneg hγ _)

lemma weightedCoeffBound_subst {σ : Type} [Finite σ] (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) {G : σ → MvPowerSeries τ K}
    (hG1 : ∀ i, VanishesBelowDegree 1 (G i)) (hG : ∀ i, WeightedCoeffBound γ γ (G i)) {f : MvPowerSeries σ K}
    (hf : ∀ I, ‖coeff I f‖ ≤ 1) (hf2 : VanishesBelowDegree 2 f) : WeightedCoeffBound γ (γ ^ 2) (subst G f) := by
  intro J
  have has := hasSubst_of_vanishesBelowDegree_one hG1
  rw [coeff_subst has, finsum_eq_sum _ (coeff_subst_finite has f J)]
  rcases (pow_nonneg hγ (2 * J.degree)).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]; exact pow_nonneg hγ _
  rw [← le_div_iff₀ hpos]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (div_nonneg (pow_nonneg hγ _) hpos.le) fun I _ => ?_
  rw [le_div_iff₀ hpos, smul_eq_mul, norm_mul, finsupp_prod_pow_eq_multiset_prod]
  by_cases hI : I.degree < 2
  · rw [hf2 I hI, norm_zero, zero_mul, zero_mul]; exact pow_nonneg hγ _
  have hw := weightedCoeffBound_multiset_prod hγ G hG (Finsupp.toMultiset I) J
  rw [card_toMultiset_eq_degree] at hw
  calc ‖coeff I f‖ * ‖coeff J ((Finsupp.toMultiset I).map G).prod‖ * γ ^ (2 * J.degree)
      ≤ 1 * γ ^ I.degree := by
        rw [mul_assoc]
        exact mul_le_mul (hf I) hw (mul_nonneg (norm_nonneg _) hpos.le) zero_le_one
    _ ≤ γ ^ 2 := by rw [one_mul]; exact pow_le_pow_of_le_one hγ hγ1 (by omega)

end

end Desingularization.SemistableReduction.UniversalPolydiscs.NewtonIteration
