import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.SeriesFamilies.CubeRestrictionDefs
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies.CubeGaussExtension
universe u

section
variable {S : Type*} [CommRing S]

structure IsUltrametricMulSeminorm (a : S → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ a x
  zero : a 0 = 0
  one : a 1 = 1
  mul : ∀ x y, a (x * y) = a x * a y
  add : ∀ x y, a (x + y) ≤ max (a x) (a y)

variable {a : S → ℝ}

theorem IsUltrametricMulSeminorm.map_neg (h : IsUltrametricMulSeminorm a) (x : S) : a (-x) = a x := by
  have h1 : a (-1) * a (-1) = 1 := by rw [← h.mul, neg_mul_neg, one_mul, h.one]
  have h2 : a (-1) = 1 := by
    have := h.nonneg (-1)
    nlinarith
  rw [show -x = -1 * x by ring, h.mul, h2, one_mul]

theorem IsUltrametricMulSeminorm.map_sum_le (h : IsUltrametricMulSeminorm a) {β : Type*} (s : Finset β) (l : β → S) {t : ℝ} (ht : 0 ≤ t)
    (hl : ∀ j ∈ s, a (l j) ≤ t) : a (∑ j ∈ s, l j) ≤ t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.zero, ht]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h.add _ _).trans (max_le (hl j (Finset.mem_insert_self j s))
      (ih fun j' hj' => hl j' (Finset.mem_insert_of_mem hj')))

theorem IsUltrametricMulSeminorm.map_sum_eq_of_lt (h : IsUltrametricMulSeminorm a) {β : Type*} {s : Finset β} {l : β → S} {k : β} (hk : k ∈ s)
    (hmax : ∀ j ∈ s, j ≠ k → a (l j) < a (l k)) : a (∑ i ∈ s, l i) = a (l k) :=
  IsNonarchimedean.apply_sum_eq_of_lt _ h.add h.map_neg hk hmax
end

section
variable {S : Type*} [CommRing S] {ι : Type*} [Fintype ι] {a : S → ℝ} (r : ι → ℝ)

noncomputable def monomialWeight (d : ι →₀ ℕ) : ℝ := ∏ j, r j ^ d j

theorem monomialWeight_add (d e : ι →₀ ℕ) : monomialWeight r (d + e) = monomialWeight r d * monomialWeight r e := by
  simp [monomialWeight, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]

theorem monomialWeight_zero : monomialWeight r 0 = 1 := by simp [monomialWeight]

theorem monomialWeight_pos (hr : ∀ j, 0 < r j) (d : ι →₀ ℕ) : 0 < monomialWeight r d :=
  Finset.prod_pos fun j _ => pow_pos (hr j) _

variable (a)
noncomputable def weightedCoeff (p : MvPolynomial ι S) (d : ι →₀ ℕ) : ℝ := a (MvPolynomial.coeff d p) * monomialWeight r d
noncomputable def weightedGaussNorm (p : MvPolynomial ι S) : ℝ := ⨆ d, weightedCoeff a r p d
variable {a}

variable {r}
theorem weightedCoeff_nonneg (h : IsUltrametricMulSeminorm a) (hr : ∀ j, 0 < r j) (p : MvPolynomial ι S) (d : ι →₀ ℕ) : 0 ≤ weightedCoeff a r p d :=
  mul_nonneg (h.nonneg _) (monomialWeight_pos r hr d).le

theorem weightedCoeff_eq_zero_of_not_mem_support (h : IsUltrametricMulSeminorm a) (p : MvPolynomial ι S) {d : ι →₀ ℕ} (hd : d ∉ p.support) : weightedCoeff a r p d = 0 := by
  rw [MvPolynomial.notMem_support_iff] at hd
  simp [weightedCoeff, hd, h.zero]

theorem exists_forall_weightedCoeff_le (h : IsUltrametricMulSeminorm a) (hr : ∀ j, 0 < r j) (p : MvPolynomial ι S) :
    ∃ d, ∀ e, weightedCoeff a r p e ≤ weightedCoeff a r p d := by
  rcases p.support.eq_empty_or_nonempty with he | hne
  · refine ⟨0, fun e => ?_⟩
    rw [weightedCoeff_eq_zero_of_not_mem_support h p (by rw [he]; exact Finset.notMem_empty e)]
    exact weightedCoeff_nonneg h hr p 0
  · obtain ⟨d, -, hd⟩ := Finset.exists_max_image p.support (weightedCoeff a r p) hne
    refine ⟨d, fun e => ?_⟩
    by_cases he : e ∈ p.support
    · exact hd e he
    · rw [weightedCoeff_eq_zero_of_not_mem_support h p he]; exact weightedCoeff_nonneg h hr p d

theorem bddAbove_range_weightedCoeff (h : IsUltrametricMulSeminorm a) (hr : ∀ j, 0 < r j) (p : MvPolynomial ι S) : BddAbove (Set.range (weightedCoeff a r p)) := by
  obtain ⟨d, hd⟩ := exists_forall_weightedCoeff_le h hr p
  exact ⟨weightedCoeff a r p d, by rintro _ ⟨e, rfl⟩; exact hd e⟩

theorem weightedCoeff_le_weightedGaussNorm (h : IsUltrametricMulSeminorm a) (hr : ∀ j, 0 < r j) (p : MvPolynomial ι S) (d : ι →₀ ℕ) : weightedCoeff a r p d ≤ weightedGaussNorm a r p :=
  le_ciSup (bddAbove_range_weightedCoeff h hr p) d

theorem weightedGaussNorm_le {p : MvPolynomial ι S} {t : ℝ} (hb : ∀ d, weightedCoeff a r p d ≤ t) : weightedGaussNorm a r p ≤ t := ciSup_le hb

theorem exists_weightedGaussNorm_eq_weightedCoeff (h : IsUltrametricMulSeminorm a) (hr : ∀ j, 0 < r j) (p : MvPolynomial ι S) : ∃ d, weightedGaussNorm a r p = weightedCoeff a r p d := by
  obtain ⟨d, hd⟩ := exists_forall_weightedCoeff_le h hr p
  exact ⟨d, le_antisymm (weightedGaussNorm_le hd) (weightedCoeff_le_weightedGaussNorm h hr p d)⟩

theorem weightedGaussNorm_nonneg (h : IsUltrametricMulSeminorm a) (hr : ∀ j, 0 < r j) (p : MvPolynomial ι S) : 0 ≤ weightedGaussNorm a r p :=
  (weightedCoeff_nonneg h hr p 0).trans (weightedCoeff_le_weightedGaussNorm h hr p 0)

theorem weightedGaussNorm_add_le (h : IsUltrametricMulSeminorm a) (hr : ∀ j, 0 < r j) (p q : MvPolynomial ι S) :
    weightedGaussNorm a r (p + q) ≤ max (weightedGaussNorm a r p) (weightedGaussNorm a r q) := by
  apply weightedGaussNorm_le
  intro d
  have hw := (monomialWeight_pos r hr d).le
  have e1 := weightedCoeff_le_weightedGaussNorm h hr p d
  have e2 := weightedCoeff_le_weightedGaussNorm h hr q d
  unfold weightedCoeff at *
  rw [MvPolynomial.coeff_add_apply]
  calc a (MvPolynomial.coeff d p + MvPolynomial.coeff d q) * monomialWeight r d
      ≤ max (a (MvPolynomial.coeff d p)) (a (MvPolynomial.coeff d q)) * monomialWeight r d :=
        mul_le_mul_of_nonneg_right (h.add _ _) hw
    _ = max (a (MvPolynomial.coeff d p) * monomialWeight r d) (a (MvPolynomial.coeff d q) * monomialWeight r d) :=
        max_mul_of_nonneg _ _ hw
    _ ≤ _ := max_le_max e1 e2

theorem weightedGaussNorm_C (h : IsUltrametricMulSeminorm a) (hr : ∀ j, 0 < r j) (c : S) : weightedGaussNorm a r (MvPolynomial.C c : MvPolynomial ι S) = a c := by
  classical
  apply le_antisymm
  · apply weightedGaussNorm_le
    intro d
    unfold weightedCoeff
    rw [MvPolynomial.coeff_C]
    split_ifs with hd
    · subst hd; rw [monomialWeight_zero, mul_one]
    · rw [h.zero, zero_mul]; exact h.nonneg c
  · have := weightedCoeff_le_weightedGaussNorm h hr (MvPolynomial.C c : MvPolynomial ι S) 0
    unfold weightedCoeff at this
    rwa [MvPolynomial.coeff_C, if_pos rfl, monomialWeight_zero, mul_one] at this

theorem weightedGaussNorm_X (h : IsUltrametricMulSeminorm a) (hr : ∀ j, 0 < r j) (j : ι) : weightedGaussNorm a r (MvPolynomial.X j : MvPolynomial ι S) = r j := by
  classical
  have hw : monomialWeight r (Finsupp.single j 1) = r j := by
    unfold monomialWeight
    rw [Finset.prod_eq_single j (fun b _ hb => by rw [Finsupp.single_eq_of_ne hb, pow_zero])
      (fun hj => absurd (Finset.mem_univ j) hj), Finsupp.single_eq_same, pow_one]
  apply le_antisymm
  · apply weightedGaussNorm_le
    intro d
    unfold weightedCoeff
    rw [MvPolynomial.coeff_X']
    split_ifs with hd
    · subst hd; rw [h.one, one_mul, hw]
    · rw [h.zero, zero_mul]; exact (hr j).le
  · have := weightedCoeff_le_weightedGaussNorm h hr (MvPolynomial.X j : MvPolynomial ι S) (Finsupp.single j 1)
    unfold weightedCoeff at this
    rwa [MvPolynomial.coeff_X', if_pos rfl, h.one, one_mul, hw] at this
end
end Desingularization.SemistableReduction.BallFamilies.CubeGaussExtension
