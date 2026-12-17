import Desingularization.FunctorialResolution.FormalTubes.HahnNormConditions
universe u

namespace Desingularization.FunctorialResolution.FormalTubes

namespace HahnNorm

open HahnSeries

variable {κ : Type u} [Field κ]

lemma hahnNorm_zero : hahnNorm (0 : HahnRing κ) = 0 := by simp [hahnNorm]

lemma hahnNorm_of_ne_zero {x : HahnRing κ} (hx : x ≠ 0) : hahnNorm x = Real.exp (-((x.order : NNReal) : ℝ)) := by
  simp [hahnNorm, hx]

lemma hahnNorm_le_hahnNorm_iff {x y : HahnRing κ} (hx : x ≠ 0) (hy : y ≠ 0) : hahnNorm x ≤ hahnNorm y ↔ y.order ≤ x.order := by
  rw [hahnNorm_of_ne_zero hx, hahnNorm_of_ne_zero hy, Real.exp_le_exp, neg_le_neg_iff, NNReal.coe_le_coe]

lemma hahnNorm_nonneg (x : HahnRing κ) : 0 ≤ hahnNorm x := by
  unfold hahnNorm; split_ifs
  · exact le_refl _
  · exact (Real.exp_pos _).le

lemma hahnNorm_le_one (x : HahnRing κ) : hahnNorm x ≤ 1 := by
  unfold hahnNorm; split_ifs
  · exact zero_le_one
  · exact Real.exp_le_one_iff.2 (neg_nonpos.2 (NNReal.coe_nonneg _))

lemma hahnNorm_mul (x y : HahnRing κ) : hahnNorm (x * y) = hahnNorm x * hahnNorm y := by
  by_cases hx : x = 0
  · simp [hx, hahnNorm_zero]
  by_cases hy : y = 0
  · simp [hy, hahnNorm_zero]
  rw [hahnNorm_of_ne_zero (mul_ne_zero hx hy), hahnNorm_of_ne_zero hx, hahnNorm_of_ne_zero hy, HahnSeries.order_mul hx hy,
    ← Real.exp_add, NNReal.coe_add, neg_add]

lemma hahnNorm_add_le_max (x y : HahnRing κ) : hahnNorm (x + y) ≤ max (hahnNorm x) (hahnNorm y) := by
  by_cases hxy : x + y = 0
  · rw [hxy, hahnNorm_zero]; exact le_max_of_le_left (hahnNorm_nonneg x)
  by_cases hx : x = 0
  · rw [hx, zero_add]; exact le_max_right _ _
  by_cases hy : y = 0
  · rw [hy, add_zero]; exact le_max_left _ _
  have h := HahnSeries.min_order_le_order_add hxy
  rcases le_total x.order y.order with h1 | h1
  · rw [min_eq_left h1] at h; exact le_max_of_le_left ((hahnNorm_le_hahnNorm_iff hxy hx).2 h)
  · rw [min_eq_right h1] at h; exact le_max_of_le_right ((hahnNorm_le_hahnNorm_iff hxy hy).2 h)

lemma hahnNorm_one : hahnNorm (1 : HahnRing κ) = 1 := by
  rw [hahnNorm_of_ne_zero one_ne_zero, HahnSeries.order_one]; simp

lemma hahnNorm_neg (x : HahnRing κ) : hahnNorm (-x) = hahnNorm x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [hahnNorm_of_ne_zero (neg_ne_zero.2 hx), hahnNorm_of_ne_zero hx, HahnSeries.order_neg]

lemma hahnNorm_eq_zero_iff {x : HahnRing κ} : hahnNorm x = 0 ↔ x = 0 := by
  constructor
  · intro h; by_contra hx; rw [hahnNorm_of_ne_zero hx] at h; exact (Real.exp_pos _).ne' h
  · rintro rfl; exact hahnNorm_zero

lemma order_pos_of_coeff_zero {w : HahnRing κ} (hw0 : w ≠ 0) (hw : w.coeff 0 = 0) : 0 < w.order := by
  rw [pos_iff_ne_zero]; intro h
  exact hw0 (HahnSeries.coeff_order_eq_zero.1 (by rw [h]; exact hw))

lemma order_eq_zero_iff {x : HahnRing κ} (hx : x ≠ 0) : x.order = 0 ↔ x.coeff 0 ≠ 0 := by
  constructor
  · intro h; rw [← h]; exact mt HahnSeries.coeff_order_eq_zero.1 hx
  · intro hc; exact le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hc) zero_le

lemma order_top_pos_of_coeff_zero {w : HahnRing κ} (hw : w.coeff 0 = 0) : 0 < w.orderTop := by
  by_cases h : w = 0
  · simp [h]
  rw [HahnSeries.zero_lt_orderTop_iff h]; exact order_pos_of_coeff_zero h hw

lemma coeff_zero_mul_eq_zero {x : HahnRing κ} (y : HahnRing κ) (hx : x.coeff 0 = 0) : (x * y).coeff 0 = 0 := by
  by_cases hx0 : x = 0
  · simp [hx0]
  by_cases hy0 : y = 0
  · simp [hy0]
  apply HahnSeries.coeff_eq_zero_of_lt_order
  rw [HahnSeries.order_mul hx0 hy0]
  exact lt_of_lt_of_le (order_pos_of_coeff_zero hx0 hx) le_self_add

lemma residue_mul (x y : HahnRing κ) : residue (x * y) = residue x * residue y := by
  unfold residue
  have hx : x = HahnSeries.single 0 (x.coeff 0) + (x - HahnSeries.single 0 (x.coeff 0)) := by abel
  conv_lhs => rw [hx]
  rw [add_mul, HahnSeries.coeff_add, HahnSeries.coeff_single_zero_mul,
    coeff_zero_mul_eq_zero _ (by rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_same, sub_self]), add_zero]

lemma residue_add (x y : HahnRing κ) : residue (x + y) = residue x + residue y := HahnSeries.coeff_add

lemma residue_one : residue (1 : HahnRing κ) = 1 := by simp [residue, HahnSeries.coeff_one]

lemma residue_eq_zero_iff {x : HahnRing κ} : residue x = 0 ↔ hahnNorm x < 1 := by
  by_cases hx : x = 0
  · simp [hx, residue, hahnNorm_zero]
  rw [hahnNorm_of_ne_zero hx, Real.exp_lt_one_iff, neg_lt_zero, NNReal.coe_pos, residue]
  refine ⟨order_pos_of_coeff_zero hx, fun h => ?_⟩
  by_contra hc
  exact h.ne' ((order_eq_zero_iff hx).2 hc)

lemma isUnit_of_coeff_zero_ne_zero {x : HahnRing κ} (hx : x.coeff 0 ≠ 0) : IsUnit x := by
  set c := x.coeff 0
  have hw : IsUnit (HahnSeries.single (0 : NNReal) c⁻¹ * x) := by
    apply HahnSeries.isUnit_of_orderTop_pos
    apply order_top_pos_of_coeff_zero
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_zero_mul, HahnSeries.coeff_one, if_pos rfl,
      inv_mul_cancel₀ hx, sub_self]
  have hc : IsUnit (HahnSeries.single (0 : NNReal) c) :=
    IsUnit.of_mul_eq_one (HahnSeries.single (0 : NNReal) c⁻¹)
      (by rw [HahnSeries.single_mul_single, add_zero, mul_inv_cancel₀ hx, HahnSeries.single_zero_one])
  have e : x = HahnSeries.single (0 : NNReal) c * (HahnSeries.single (0 : NNReal) c⁻¹ * x) := by
    rw [← mul_assoc, HahnSeries.single_mul_single, add_zero, mul_inv_cancel₀ hx,
      HahnSeries.single_zero_one, one_mul]
  rw [e]; exact hc.mul hw

lemma isUnit_iff_hahnNorm_eq_one {x : HahnRing κ} : IsUnit x ↔ hahnNorm x = 1 := by
  constructor
  · intro hu
    obtain ⟨y, hxy⟩ := hu.exists_right_inv
    have h1 : residue x * residue y = 1 := by rw [← residue_mul, hxy, residue_one]
    have hx0 : x ≠ 0 := hu.ne_zero
    rw [hahnNorm_of_ne_zero hx0, (order_eq_zero_iff hx0).2 (left_ne_zero_of_mul_eq_one h1)]; simp
  · intro h
    have hx0 : x ≠ 0 := by rintro rfl; rw [hahnNorm_zero] at h; exact zero_ne_one h
    rw [hahnNorm_of_ne_zero hx0, Real.exp_eq_one_iff, neg_eq_zero, NNReal.coe_eq_zero] at h
    exact isUnit_of_coeff_zero_ne_zero ((order_eq_zero_iff hx0).1 h)

noncomputable def shiftDown (a : NNReal) (x : HahnRing κ) : HahnRing κ where
  coeff g := x.coeff (g + a)
  isPWO_support' := by
    refine (x.isPWO_support.image_of_monotone
      (f := fun h : NNReal => h - a) (fun _ _ h => tsub_le_tsub_right h a)).mono ?_
    intro g hg
    exact ⟨g + a, hg, add_tsub_cancel_right g a⟩

lemma shiftDown_coeff (a : NNReal) (x : HahnRing κ) (g : NNReal) : (shiftDown a x).coeff g = x.coeff (g + a) := rfl

lemma single_order_mul_shiftDown (x : HahnRing κ) : HahnSeries.single x.order (1 : κ) * shiftDown x.order x = x := by
  ext g
  rcases le_or_gt x.order g with h | h
  · obtain ⟨c, rfl⟩ : ∃ c, g = c + x.order := ⟨g - x.order, (tsub_add_cancel_of_le h).symm⟩
    rw [HahnSeries.coeff_single_mul_add, one_mul, shiftDown_coeff]
  · rw [HahnSeries.coeff_eq_zero_of_lt_order h]
    by_cases hs : shiftDown x.order x = 0
    · rw [hs, mul_zero, HahnSeries.coeff_zero]
    apply HahnSeries.coeff_eq_zero_of_lt_order
    rw [HahnSeries.order_mul (HahnSeries.single_ne_zero one_ne_zero) hs,
      HahnSeries.order_single one_ne_zero]
    exact lt_of_lt_of_le h le_self_add

lemma isUnit_shiftDown_order {x : HahnRing κ} (hx : x ≠ 0) : IsUnit (shiftDown x.order x) := by
  apply isUnit_of_coeff_zero_ne_zero
  rw [shiftDown_coeff, zero_add]
  exact mt HahnSeries.coeff_order_eq_zero.1 hx

lemma dvd_iff_order_le {x y : HahnRing κ} (hy : y ≠ 0) : y ∣ x ↔ x = 0 ∨ y.order ≤ x.order := by
  constructor
  · rintro ⟨z, rfl⟩
    by_cases hz : z = 0
    · left; simp [hz]
    · right; rw [HahnSeries.order_mul hy hz]; exact le_self_add
  · intro h
    by_cases hx : x = 0
    · rw [hx]; exact dvd_zero _
    have h : y.order ≤ x.order := h.resolve_left hx
    have h1 : y ∣ HahnSeries.single y.order (1 : κ) :=
      ((isUnit_shiftDown_order hy).dvd_mul_right).1 (by rw [single_order_mul_shiftDown y])
    have h2 : HahnSeries.single y.order (1 : κ) ∣ HahnSeries.single x.order (1 : κ) :=
      ⟨HahnSeries.single (x.order - y.order) 1, by
        rw [HahnSeries.single_mul_single, one_mul, add_tsub_cancel_of_le h]⟩
    rw [← single_order_mul_shiftDown x]
    exact (h1.trans h2).mul_right _

lemma dvd_iff_hahnNorm_le {x y : HahnRing κ} (hy : y ≠ 0) : y ∣ x ↔ hahnNorm x ≤ hahnNorm y := by
  rw [dvd_iff_order_le hy]
  by_cases hx : x = 0
  · simp [hx, hahnNorm_zero, hahnNorm_nonneg]
  rw [hahnNorm_le_hahnNorm_iff hx hy]; simp [hx]

lemma mem_span_pow_smul_top_iff {t : HahnRing κ} (ht : t ≠ 0) (n : ℕ) (z : HahnRing κ) :
    z ∈ ((Ideal.span {t}) ^ n • ⊤ : Submodule (HahnRing κ) (HahnRing κ)) ↔ ∀ g < n • t.order, z.coeff g = 0 := by
  have e : ((Ideal.span {t}) ^ n • ⊤ : Submodule (HahnRing κ) (HahnRing κ)) = Ideal.span {t ^ n} := by
    rw [Ideal.smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow]
  rw [e, Ideal.mem_span_singleton, dvd_iff_order_le (pow_ne_zero n ht), HahnSeries.order_pow]
  constructor
  · rintro (rfl | h) g hg
    · simp
    · exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hg h)
  · intro h
    by_cases hz : z = 0
    · exact Or.inl hz
    refine Or.inr ?_
    by_contra hlt
    push Not at hlt
    exact hz (HahnSeries.coeff_order_eq_zero.1 (h _ hlt))

lemma smodEq_span_pow_iff {t : HahnRing κ} (ht : t ≠ 0) (n : ℕ) (x y : HahnRing κ) :
    x ≡ y [SMOD ((Ideal.span {t}) ^ n • ⊤ : Submodule (HahnRing κ) (HahnRing κ))] ↔
      ∀ g < n • t.order, x.coeff g = y.coeff g := by
  rw [SModEq.sub_mem, mem_span_pow_smul_top_iff ht]
  simp only [HahnSeries.coeff_sub, sub_eq_zero]

lemma exists_nat_lt_nsmul {a : NNReal} (ha : 0 < a) (g : NNReal) : ∃ n : ℕ, g < n • a := by
  obtain ⟨n, hn⟩ := Archimedean.arch g ha
  exact ⟨n + 1, by rw [succ_nsmul]; exact lt_of_le_of_lt hn (lt_add_of_pos_right _ ha)⟩

lemma order_pos_of_hahnNorm_lt_one {t : HahnRing κ} (ht : t ≠ 0) (ht1 : hahnNorm t < 1) : 0 < t.order := by
  rw [hahnNorm_of_ne_zero ht, Real.exp_lt_one_iff, neg_lt_zero, NNReal.coe_pos] at ht1
  exact ht1

lemma isHausdorff_of_hahnNorm_lt_one {t : HahnRing κ} (ht : t ≠ 0) (ht1 : hahnNorm t < 1) :
    IsHausdorff (Ideal.span {t}) (HahnRing κ) := by
  refine ⟨fun x h => ?_⟩
  ext g
  obtain ⟨n, hn⟩ := exists_nat_lt_nsmul (order_pos_of_hahnNorm_lt_one ht ht1) g
  have h' := h n
  rw [smodEq_span_pow_iff ht] at h'
  exact h' g hn

lemma isPrecomplete_of_hahnNorm_lt_one {t : HahnRing κ} (ht : t ≠ 0) (ht1 : hahnNorm t < 1) :
    IsPrecomplete (Ideal.span {t}) (HahnRing κ) := by
  refine ⟨fun f hf => ?_⟩
  have ha := order_pos_of_hahnNorm_lt_one ht ht1
  have hc : ∀ m n, m ≤ n → ∀ g < m • t.order, (f m).coeff g = (f n).coeff g :=
    fun m n hmn => (smodEq_span_pow_iff ht m _ _).1 (hf hmn)
  have hc' : ∀ m n g, g < m • t.order → g < n • t.order → (f m).coeff g = (f n).coeff g := by
    intro m n g hm hn
    rcases le_total m n with h | h
    · exact hc m n h g hm
    · exact (hc n m h g hn).symm
  choose N hN using exists_nat_lt_nsmul ha
  let L : HahnRing κ :=
    { coeff := fun g => (f (N g)).coeff g
      isPWO_support' := by
        rw [Set.isPWO_iff_isWF, Set.isWF_iff_no_descending_seq]
        intro s hs hmem
        refine Set.isWF_iff_no_descending_seq.1 (f (N (s 0))).isWF_support s hs (fun k => ?_)
        have hk : s k ≤ s 0 := hs.antitone (Nat.zero_le k)
        have := hmem k
        simp only [Function.mem_support] at this
        rw [hc' (N (s k)) (N (s 0)) (s k) (hN _) (lt_of_le_of_lt hk (hN _))] at this
        exact this }
  refine ⟨L, fun n => ?_⟩
  rw [smodEq_span_pow_iff ht]
  intro g hg
  exact hc' n (N g) g hg (hN g)

lemma isAdicCompleteNonZeroDivisor_of_hahnNorm_lt_one {t : HahnRing κ} (ht : t ≠ 0) (ht1 : hahnNorm t < 1) : IsAdicCompleteNonZeroDivisor (HahnRing κ) t :=
  ⟨mem_nonZeroDivisors_of_ne_zero ht,
    { toIsHausdorff := isHausdorff_of_hahnNorm_lt_one ht ht1, toIsPrecomplete := isPrecomplete_of_hahnNorm_lt_one ht ht1 }⟩

end HahnNorm

open HahnNorm in
theorem hahnNorm_properties : HahnNormProperties.{u} := by
  intro κ _
  exact ⟨hahnNorm_mul, hahnNorm_add_le_max, fun x => ⟨hahnNorm_nonneg x, hahnNorm_le_one x⟩, hahnNorm_one, hahnNorm_neg, fun _ => hahnNorm_eq_zero_iff,
    fun _ _ hy => dvd_iff_hahnNorm_le hy, fun _ => isUnit_iff_hahnNorm_eq_one, fun x y => ⟨residue_mul x y, residue_add x y⟩, residue_one,
    fun _ => residue_eq_zero_iff, fun _ ht ht1 => isAdicCompleteNonZeroDivisor_of_hahnNorm_lt_one ht ht1⟩

end Desingularization.FunctorialResolution.FormalTubes
