import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeConditions
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeGaussExtensionExists
universe u

section
variable {S : Type*} [CommRing S]

structure IsMulUltrametricSeminorm (a : S → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ a x
  zero : a 0 = 0
  one : a 1 = 1
  mul : ∀ x y, a (x * y) = a x * a y
  add : ∀ x y, a (x + y) ≤ max (a x) (a y)

variable {a : S → ℝ}

theorem IsMulUltrametricSeminorm.map_neg (h : IsMulUltrametricSeminorm a) (x : S) : a (-x) = a x := by
  have h1 : a (-1) * a (-1) = 1 := by rw [← h.mul, neg_mul_neg, one_mul, h.one]
  have h2 : a (-1) = 1 := by
    have h0 := h.nonneg (-1)
    nlinarith
  rw [show -x = -1 * x by ring, h.mul, h2, one_mul]

theorem IsMulUltrametricSeminorm.map_sum_le (h : IsMulUltrametricSeminorm a) {β : Type*} (s : Finset β) (l : β → S) {t : ℝ} (ht : 0 ≤ t)
    (hl : ∀ j ∈ s, a (l j) ≤ t) : a (∑ j ∈ s, l j) ≤ t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.zero, ht]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    refine (h.add _ _).trans (max_le ?_ ?_)
    · exact hl j (Finset.mem_insert_self j s)
    · exact ih fun j' hj' => hl j' (Finset.mem_insert_of_mem hj')

theorem IsMulUltrametricSeminorm.map_sum_eq_of_lt (h : IsMulUltrametricSeminorm a) {β : Type*} {s : Finset β} {l : β → S} {k : β} (hk : k ∈ s)
    (hmax : ∀ j ∈ s, j ≠ k → a (l j) < a (l k)) : a (∑ i ∈ s, l i) = a (l k) :=
  IsNonarchimedean.apply_sum_eq_of_lt _ h.add h.map_neg hk hmax
end

section
variable {S : Type*} [CommRing S] {ι : Type*} [Fintype ι] {a : S → ℝ} (r : ι → ℝ)

noncomputable def radiusWeight (d : ι →₀ ℕ) : ℝ := ∏ j, r j ^ d j

theorem radiusWeight_add (d e : ι →₀ ℕ) : radiusWeight r (d + e) = radiusWeight r d * radiusWeight r e := by
  simp [radiusWeight, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]

theorem radiusWeight_zero : radiusWeight r 0 = 1 := by simp [radiusWeight]

theorem radiusWeight_pos (hr : ∀ j, 0 < r j) (d : ι →₀ ℕ) : 0 < radiusWeight r d :=
  Finset.prod_pos fun j _ => pow_pos (hr j) _

variable (a)
noncomputable def weightedCoeff (p : MvPolynomial ι S) (d : ι →₀ ℕ) : ℝ := a (MvPolynomial.coeff d p) * radiusWeight r d
noncomputable def weightedGaussNorm (p : MvPolynomial ι S) : ℝ := ⨆ d, weightedCoeff a r p d
variable {a}

variable {r}
theorem weightedCoeff_nonneg (h : IsMulUltrametricSeminorm a) (hr : ∀ j, 0 < r j) (p : MvPolynomial ι S) (d : ι →₀ ℕ) : 0 ≤ weightedCoeff a r p d :=
  mul_nonneg (h.nonneg _) (radiusWeight_pos r hr d).le

theorem weightedCoeff_eq_zero (h : IsMulUltrametricSeminorm a) (p : MvPolynomial ι S) {d : ι →₀ ℕ} (hd : d ∉ p.support) : weightedCoeff a r p d = 0 := by
  rw [MvPolynomial.notMem_support_iff] at hd
  simp [weightedCoeff, hd, h.zero]

theorem exists_forall_weightedCoeff_le (h : IsMulUltrametricSeminorm a) (hr : ∀ j, 0 < r j) (p : MvPolynomial ι S) :
    ∃ d, ∀ e, weightedCoeff a r p e ≤ weightedCoeff a r p d := by
  rcases p.support.eq_empty_or_nonempty with he | hne
  · refine ⟨0, fun e => ?_⟩
    have hn : e ∉ p.support := by rw [he]; exact Finset.notMem_empty e
    rw [weightedCoeff_eq_zero h p hn]
    exact weightedCoeff_nonneg h hr p 0
  · obtain ⟨d, -, hd⟩ := Finset.exists_max_image p.support (weightedCoeff a r p) hne
    refine ⟨d, fun e => ?_⟩
    by_cases he : e ∈ p.support
    · exact hd e he
    · rw [weightedCoeff_eq_zero h p he]
      exact weightedCoeff_nonneg h hr p d

theorem bddAbove_range_weightedCoeff (h : IsMulUltrametricSeminorm a) (hr : ∀ j, 0 < r j) (p : MvPolynomial ι S) : BddAbove (Set.range (weightedCoeff a r p)) := by
  obtain ⟨d, hd⟩ := exists_forall_weightedCoeff_le h hr p
  refine ⟨weightedCoeff a r p d, ?_⟩
  rintro _ ⟨e, rfl⟩
  exact hd e

theorem weightedCoeff_le_weightedGaussNorm (h : IsMulUltrametricSeminorm a) (hr : ∀ j, 0 < r j) (p : MvPolynomial ι S) (d : ι →₀ ℕ) : weightedCoeff a r p d ≤ weightedGaussNorm a r p :=
  le_ciSup (bddAbove_range_weightedCoeff h hr p) d

theorem weightedGaussNorm_le {p : MvPolynomial ι S} {t : ℝ} (hb : ∀ d, weightedCoeff a r p d ≤ t) : weightedGaussNorm a r p ≤ t := ciSup_le hb

theorem exists_weightedGaussNorm_eq_weightedCoeff (h : IsMulUltrametricSeminorm a) (hr : ∀ j, 0 < r j) (p : MvPolynomial ι S) : ∃ d, weightedGaussNorm a r p = weightedCoeff a r p d := by
  obtain ⟨d, hd⟩ := exists_forall_weightedCoeff_le h hr p
  exact ⟨d, le_antisymm (weightedGaussNorm_le hd) (weightedCoeff_le_weightedGaussNorm h hr p d)⟩

theorem weightedGaussNorm_nonneg (h : IsMulUltrametricSeminorm a) (hr : ∀ j, 0 < r j) (p : MvPolynomial ι S) : 0 ≤ weightedGaussNorm a r p :=
  (weightedCoeff_nonneg h hr p 0).trans (weightedCoeff_le_weightedGaussNorm h hr p 0)

theorem weightedGaussNorm_add_le (h : IsMulUltrametricSeminorm a) (hr : ∀ j, 0 < r j) (p q : MvPolynomial ι S) :
    weightedGaussNorm a r (p + q) ≤ max (weightedGaussNorm a r p) (weightedGaussNorm a r q) := by
  apply weightedGaussNorm_le
  intro d
  have hw := (radiusWeight_pos r hr d).le
  have e1 := weightedCoeff_le_weightedGaussNorm h hr p d
  have e2 := weightedCoeff_le_weightedGaussNorm h hr q d
  unfold weightedCoeff at *
  rw [MvPolynomial.coeff_add_apply]
  calc a (MvPolynomial.coeff d p + MvPolynomial.coeff d q) * radiusWeight r d
      ≤ max (a (MvPolynomial.coeff d p)) (a (MvPolynomial.coeff d q)) * radiusWeight r d :=
        mul_le_mul_of_nonneg_right (h.add _ _) hw
    _ = max (a (MvPolynomial.coeff d p) * radiusWeight r d) (a (MvPolynomial.coeff d q) * radiusWeight r d) :=
        max_mul_of_nonneg _ _ hw
    _ ≤ _ := max_le_max e1 e2

theorem weightedGaussNorm_C (h : IsMulUltrametricSeminorm a) (hr : ∀ j, 0 < r j) (c : S) : weightedGaussNorm a r (MvPolynomial.C c : MvPolynomial ι S) = a c := by
  classical
  apply le_antisymm
  · apply weightedGaussNorm_le
    intro d
    unfold weightedCoeff
    rw [MvPolynomial.coeff_C]
    split_ifs with hd
    · subst hd
      rw [radiusWeight_zero, mul_one]
    · rw [h.zero, zero_mul]
      exact h.nonneg c
  · have hle := weightedCoeff_le_weightedGaussNorm h hr (MvPolynomial.C c : MvPolynomial ι S) 0
    unfold weightedCoeff at hle
    rwa [MvPolynomial.coeff_C, if_pos rfl, radiusWeight_zero, mul_one] at hle

theorem weightedGaussNorm_X (h : IsMulUltrametricSeminorm a) (hr : ∀ j, 0 < r j) (j : ι) : weightedGaussNorm a r (MvPolynomial.X j : MvPolynomial ι S) = r j := by
  classical
  have hw : radiusWeight r (Finsupp.single j 1) = r j := by
    unfold radiusWeight
    rw [Finset.prod_eq_single j (fun b _ hb => by rw [Finsupp.single_eq_of_ne hb, pow_zero])
      (fun hj => absurd (Finset.mem_univ j) hj), Finsupp.single_eq_same, pow_one]
  apply le_antisymm
  · apply weightedGaussNorm_le
    intro d
    unfold weightedCoeff
    rw [MvPolynomial.coeff_X']
    split_ifs with hd
    · subst hd
      rw [h.one, one_mul, hw]
    · rw [h.zero, zero_mul]
      exact (hr j).le
  · have hle := weightedCoeff_le_weightedGaussNorm h hr (MvPolynomial.X j : MvPolynomial ι S) (Finsupp.single j 1)
    unfold weightedCoeff at hle
    rwa [MvPolynomial.coeff_X', if_pos rfl, h.one, one_mul, hw] at hle
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CubeGaussExtensionExists
