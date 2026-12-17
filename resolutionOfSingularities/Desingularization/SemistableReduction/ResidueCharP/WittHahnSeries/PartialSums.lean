import Desingularization.SemistableReduction.ResidueCharP.WittHahnSeries.TeichmullerSeriesModel

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries
namespace TeichmullerDigits

variable {W : Type*} [CommRing W]

def partialSum (π : W) (e : ℝ) (α : HahnSeries ℝ W) (g : ℝ) (M : ℕ) : W :=
  ∑ n ∈ Finset.range M, α.coeff (g + n * e) * π ^ n

def IsBaseExponent (e : ℝ) (α : HahnSeries ℝ W) (g : ℝ) : Prop := ∀ n : ℕ, 0 < n → α.coeff (g - n * e) = 0

def PartialSumsDivisible (π : W) (e : ℝ) (α : HahnSeries ℝ W) : Prop :=
  ∀ g, IsBaseExponent e α g → ∀ M : ℕ, π ^ M ∣ partialSum π e α g M

theorem isBaseExponent_sub_nat_mul {e : ℝ} {α : HahnSeries ℝ W} {g : ℝ} (h : IsBaseExponent e α g) (k : ℕ) :
    IsBaseExponent e α (g - k * e) := by
  intro n hn
  have := h (n + k) (by omega)
  rw [show g - (k:ℝ) * e - (n:ℝ) * e = g - ((n + k : ℕ) : ℝ) * e by push_cast; ring]
  exact this

theorem partialSum_sub_mul_eq_pow_mul (π : W) {e : ℝ} {α : HahnSeries ℝ W} {g : ℝ} (h : IsBaseExponent e α g) (k M : ℕ) :
    partialSum π e α (g - k * e) (k + M) = π ^ k * partialSum π e α g M := by
  unfold partialSum
  rw [Finset.sum_range_add, Finset.sum_eq_zero, zero_add, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [show g - (k:ℝ) * e + ((k + x : ℕ) : ℝ) * e = g + (x:ℝ) * e by push_cast; ring, pow_add]
    ring
  · intro n hn
    have hn' := Finset.mem_range.1 hn
    have := h (k - n) (by omega)
    rw [show g - (k:ℝ) * e + (n:ℝ) * e = g - ((k - n : ℕ) : ℝ) * e by
      rw [Nat.cast_sub hn'.le]; ring, this, zero_mul]

theorem exists_coeff_eq_zero_of_lt (α : HahnSeries ℝ W) : ∃ a : ℝ, ∀ v < a, α.coeff v = 0 :=
  ⟨α.order, fun _ hv => HahnSeries.coeff_eq_zero_of_lt_order hv⟩

theorem isBaseExponent_of_le {e : ℝ} (he : 0 < e) {α : HahnSeries ℝ W} {a g : ℝ}
    (ha : ∀ v < a, α.coeff v = 0) (hg : g ≤ a) : IsBaseExponent e α g := by
  intro n hn
  apply ha
  have : (0:ℝ) < (n:ℝ) * e := mul_pos (Nat.cast_pos.2 hn) he
  linarith

theorem exists_sub_nat_mul_le {e : ℝ} (he : 0 < e) (g a : ℝ) : ∃ k : ℕ, g - k * e ≤ a := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((g - a) / e)
  refine ⟨k, ?_⟩
  rw [div_lt_iff₀ he] at hk
  linarith

theorem exists_isBaseExponent_sub {e : ℝ} (he : 0 < e) (α : HahnSeries ℝ W) (g : ℝ) :
    ∃ k : ℕ, IsBaseExponent e α (g - k * e) := by
  obtain ⟨a, ha⟩ := exists_coeff_eq_zero_of_lt α
  obtain ⟨k, hk⟩ := exists_sub_nat_mul_le he g a
  exact ⟨k, isBaseExponent_of_le he ha hk⟩

theorem pow_dvd_of_pow_add_dvd_pow_mul {π : W} (hπ : ∀ w, π * w = 0 → w = 0) {k M : ℕ} {a : W}
    (h : π ^ (k + M) ∣ π ^ k * a) : π ^ M ∣ a := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_⟩
  have hr : IsLeftRegular (π ^ k) := (isLeftRegular_of_non_zero_divisor π hπ).pow k
  exact hr (show π ^ k * a = π ^ k * (π ^ M * c) by rw [hc, pow_add, mul_assoc])

theorem partialSumsDivisible_of_pow_dvd {π : W} (hπ : ∀ w, π * w = 0 → w = 0) {e : ℝ} {γ : HahnSeries ℝ W}
    (h : ∀ g, ∃ k : ℕ, ∀ M, π ^ M ∣ partialSum π e γ (g - k * e) M) : PartialSumsDivisible π e γ := by
  intro g hg M
  obtain ⟨k, hk⟩ := h g
  have := hk (k + M)
  rw [partialSum_sub_mul_eq_pow_mul π hg] at this
  exact pow_dvd_of_pow_add_dvd_pow_mul hπ this

theorem partialSum_add (π : W) (e : ℝ) (α β : HahnSeries ℝ W) (g : ℝ) (M : ℕ) :
    partialSum π e (α + β) g M = partialSum π e α g M + partialSum π e β g M := by
  unfold partialSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [HahnSeries.coeff_add, add_mul]

theorem partialSum_sub (π : W) (e : ℝ) (α β : HahnSeries ℝ W) (g : ℝ) (M : ℕ) :
    partialSum π e (α - β) g M = partialSum π e α g M - partialSum π e β g M := by
  unfold partialSum
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [HahnSeries.coeff_sub, sub_mul]

theorem partialSumsDivisible_add {π : W} (hπ : ∀ w, π * w = 0 → w = 0) {e : ℝ} (he : 0 < e) {α β : HahnSeries ℝ W}
    (hα : PartialSumsDivisible π e α) (hβ : PartialSumsDivisible π e β) : PartialSumsDivisible π e (α + β) := by
  apply partialSumsDivisible_of_pow_dvd hπ
  intro g
  obtain ⟨a, ha⟩ := exists_coeff_eq_zero_of_lt α
  obtain ⟨b, hb⟩ := exists_coeff_eq_zero_of_lt β
  obtain ⟨k, hk⟩ := exists_sub_nat_mul_le he g (min a b)
  refine ⟨k, fun M => ?_⟩
  rw [partialSum_add]
  exact dvd_add (hα _ (isBaseExponent_of_le he ha (hk.trans (min_le_left _ _))) M)
    (hβ _ (isBaseExponent_of_le he hb (hk.trans (min_le_right _ _))) M)

theorem coeff_mul_eq_sum_finset (β α : HahnSeries ℝ W) (c : ℝ) (U : Finset ℝ)
    (hU : ∀ u, β.coeff u ≠ 0 → α.coeff (c - u) ≠ 0 → u ∈ U) :
    (β * α).coeff c = ∑ u ∈ U, β.coeff u * α.coeff (c - u) := by
  classical
  rw [HahnSeries.coeff_mul]
  have h1 : ∑ ij ∈ Finset.antidiagonal β.isPWO_support α.isPWO_support c,
      β.coeff ij.1 * α.coeff ij.2 =
      ∑ u ∈ (Finset.antidiagonal β.isPWO_support α.isPWO_support c).image Prod.fst,
        β.coeff u * α.coeff (c - u) := by
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun ij hij => ?_
      rw [Finset.mem_antidiagonal] at hij
      rw [show c - ij.1 = ij.2 by linarith [hij.2.2]]
    · intro x hx y hy hxy
      have hx' := (Finset.mem_antidiagonal.1 (Finset.mem_coe.1 hx)).2.2
      have hy' := (Finset.mem_antidiagonal.1 (Finset.mem_coe.1 hy)).2.2
      exact Prod.ext hxy (by linarith)
  rw [h1]
  apply Finset.sum_subset
  · intro u hu
    obtain ⟨ij, hij, rfl⟩ := Finset.mem_image.1 hu
    rw [Finset.mem_antidiagonal] at hij
    apply hU _ hij.1
    rw [show c - ij.1 = ij.2 by linarith [hij.2.2]]
    exact hij.2.1
  · intro u _ hu
    by_contra h
    exact hu (Finset.mem_image.2 ⟨(u, c - u), Finset.mem_antidiagonal.2
      ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h, by simp⟩, rfl⟩)

theorem exists_partialSum_mul (π : W) (e : ℝ) (β α : HahnSeries ℝ W) (g : ℝ) (M : ℕ) :
    ∃ U : Finset ℝ, (∀ u ∈ U, β.coeff u ≠ 0) ∧
      partialSum π e (β * α) g M = ∑ u ∈ U, β.coeff u * partialSum π e α (g - u) M := by
  classical
  obtain ⟨U, hUd⟩ : ∃ U : Finset ℝ, U = (Finset.range M).biUnion fun n : ℕ =>
    (Finset.antidiagonal β.isPWO_support α.isPWO_support (g + n * e)).image Prod.fst := ⟨_, rfl⟩
  refine ⟨U, ?_, ?_⟩
  · intro u hu
    rw [hUd] at hu
    obtain ⟨n, -, hu⟩ := Finset.mem_biUnion.1 hu
    obtain ⟨ij, hij, rfl⟩ := Finset.mem_image.1 hu
    exact (Finset.mem_antidiagonal.1 hij).1
  · unfold partialSum
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hU : ∀ u, β.coeff u ≠ 0 → α.coeff (g + n * e - u) ≠ 0 → u ∈ U := by
      intro u h1 h2
      rw [hUd]
      refine Finset.mem_biUnion.2 ⟨n, hn, Finset.mem_image.2 ⟨(u, g + n * e - u), ?_, rfl⟩⟩
      rw [Finset.mem_antidiagonal]
      exact ⟨h1, h2, by ring⟩
    rw [coeff_mul_eq_sum_finset β α _ U hU, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [show g + (n:ℝ) * e - u = g - u + n * e by ring, mul_assoc]

theorem partialSumsDivisible_mul {π : W} (hπ : ∀ w, π * w = 0 → w = 0) {e : ℝ} (he : 0 < e) (β : HahnSeries ℝ W)
    {α : HahnSeries ℝ W} (hα : PartialSumsDivisible π e α) : PartialSumsDivisible π e (β * α) := by
  apply partialSumsDivisible_of_pow_dvd hπ
  intro g
  obtain ⟨a, ha⟩ := exists_coeff_eq_zero_of_lt α
  obtain ⟨b, hb⟩ := exists_coeff_eq_zero_of_lt β
  obtain ⟨k, hk⟩ := exists_sub_nat_mul_le he g (a + b)
  refine ⟨k, fun M => ?_⟩
  obtain ⟨U, hU, hPS⟩ := exists_partialSum_mul π e β α (g - k * e) M
  rw [hPS]
  refine Finset.dvd_sum fun u hu => Dvd.dvd.mul_left (hα _ (isBaseExponent_of_le he ha ?_) M) _
  have hub : b ≤ u := by
    by_contra h
    exact hU u hu (hb u (not_le.1 h))
  linarith

end TeichmullerDigits

theorem nullIdealIsIdeal_of_wittVectorPRegular (hP : WittVectorPRegularAndDvdIff.{u}) : NullIdealIsIdeal.{u} := by
  intro p _ e he R _ _ _
  have hπ : ∀ w : WittVector p R, (p : WittVector p R) * w = 0 → w = 0 := fun w => (hP p R w).1
  refine ⟨{ carrier := {α | MemNullIdeal e α}, add_mem' := ?_, zero_mem' := ?_, smul_mem' := ?_ },
    fun α => Iff.rfl⟩
  · intro a b ha hb
    exact TeichmullerDigits.partialSumsDivisible_add hπ he ha hb
  · intro g _ M
    simp
  · intro c x hx
    exact TeichmullerDigits.partialSumsDivisible_mul hπ he c hx

theorem single_sub_p_mem_nullIdeal : SingleSubPMemNullIdeal.{u} := by
  intro p _ e he R _ _ _ g hg M
  classical
  have : Nontrivial R := CharP.nontrivial_of_char_ne_one (R := R) (v := p) (Fact.out : p.Prime).ne_one
  have hp0 : (p : WittVector p R) ≠ 0 := WittVector.p_nonzero p R
  let f : ℕ → WittVector p R := fun n => if g + n * e = e then (p : WittVector p R) ^ n else 0
  have hterm : ∀ n : ℕ, (HahnSeries.single e (1 : WittVector p R) -
      HahnSeries.C (p : WittVector p R) : WittHahnSeries p R).coeff (g + n * e) * (p : WittVector p R) ^ n
      = f n - f (n + 1) := by
    intro n
    have h0 : (g + ((n + 1 : ℕ) : ℝ) * e = e) ↔ (g + n * e = 0) := by
      push_cast
      constructor <;> intro h <;> linarith
    simp only [HahnSeries.coeff_sub, HahnSeries.coeff_single, HahnSeries.C_apply, f, h0]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun n _ => hterm n, Finset.sum_range_sub']
  have hf0 : f 0 = 0 := by
    have hge : g ≠ e := by
      rintro rfl
      have := hg 1 one_pos
      simp only [HahnSeries.coeff_sub, HahnSeries.coeff_single, HahnSeries.C_apply, Nat.cast_one,
        one_mul, sub_self] at this
      rw [if_pos trivial, if_neg he.ne, zero_sub, neg_eq_zero] at this
      exact hp0 this
    simp [f, hge]
  rw [hf0, zero_sub, dvd_neg]
  simp only [f]
  split_ifs
  · exact dvd_rfl
  · exact dvd_zero _

end Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion.TeichmullerSeries
