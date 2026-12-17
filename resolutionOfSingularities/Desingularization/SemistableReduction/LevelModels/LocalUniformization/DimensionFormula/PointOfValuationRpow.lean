import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.DvrDomination
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.RankOneValuation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ValuativeTest
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
open scoped NNReal
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

def pointOfValuationRpow (w : Valuation K ℝ≥0) (t : ℝ) (ht : 0 < t)
    (htr : (∀ c : k, ((w (algebraMap k K c) : ℝ)) ^ t = ((vk c : ℝ≥0) : ℝ)) ∨
      ∀ c : k, c ≠ 0 → ((w (algebraMap k K c) : ℝ)) ^ t = 1) : SeminormPoint vk K where
  R := ⊤
  v x := (w x : ℝ) ^ t
  junk := fun _ hx => absurd Algebra.mem_top hx
  nonneg x := Real.rpow_nonneg (NNReal.coe_nonneg _) t
  one := by simp
  mul x _ y _ := by rw [map_mul, NNReal.coe_mul, Real.mul_rpow (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)]
  add x _ y _ := by
    have h := w.map_add x y
    rcases le_total (w x) (w y) with hxy | hxy
    · rw [max_eq_right hxy] at h
      exact (Real.rpow_le_rpow (NNReal.coe_nonneg _) (by exact_mod_cast h) ht.le).trans (le_max_right _ _)
    · rw [max_eq_left hxy] at h
      exact (Real.rpow_le_rpow (NNReal.coe_nonneg _) (by exact_mod_cast h) ht.le).trans (le_max_left _ _)
  triv := htr
  supp x _ := by
    rw [Real.rpow_eq_zero (NNReal.coe_nonneg _) ht.ne', NNReal.coe_eq_zero, w.zero_iff]
    constructor
    · rintro rfl hu; exact hu.2.1 rfl
    · intro h; by_contra h0; exact h ⟨Algebra.mem_top, h0, Algebra.mem_top⟩

theorem mul_eq_mul_of_forall_int_nat_le_zero_iff {α β a b : ℝ} (ha : a < 0) (hb : b < 0)
    (h : ∀ (m : ℤ) (n : ℕ), 0 < n → (n * α - m * a ≤ 0 ↔ n * β - m * b ≤ 0)) : β * a = α * b := by
  have key : ∀ (m : ℤ) (n : ℕ), 0 < n → ((m : ℝ) / n ≤ α / a ↔ (m : ℝ) / n ≤ β / b) := by
    intro m n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [← neg_div_neg_eq α a, ← neg_div_neg_eq β b, div_le_div_iff₀ hn' (neg_pos.2 ha),
      div_le_div_iff₀ hn' (neg_pos.2 hb)]
    have := h m n hn
    constructor
    · intro h1; have h2 := this.1 (by linarith); linarith
    · intro h1; have h2 := this.2 (by linarith); linarith
  have hq : ∀ q : ℚ, ((q : ℝ) ≤ α / a ↔ (q : ℝ) ≤ β / b) := by
    intro q
    have e : (q : ℝ) = (q.num : ℝ) / (q.den : ℕ) := by
      rw [Rat.cast_def]
    rw [e]; exact key q.num q.den q.den_pos
  have hxy : α / a = β / b := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨q, h1, h2⟩ := exists_rat_btwn hlt
      exact absurd ((hq q).2 h2.le) (not_le.2 h1)
    · obtain ⟨q, h1, h2⟩ := exists_rat_btwn hlt
      exact absurd ((hq q).1 h2.le) (not_le.2 h1)
  rw [div_eq_div_iff ha.ne hb.ne] at hxy
  linarith

theorem rpow_le_one_iff (w : Valuation K ℝ≥0) {t : ℝ} (ht : 0 < t) (x : K) : ((w x : ℝ)) ^ t ≤ 1 ↔ w x ≤ 1 := by
  have := Real.rpow_le_rpow_iff (NNReal.coe_nonneg (w x)) zero_le_one ht
  rw [Real.one_rpow] at this
  rw [this]; exact_mod_cast Iff.rfl

theorem exists_point_hasCenter_unitBall {O : Subalgebra vk.integer K} (hO : IsRankOneValuation O) :
    ∃ w : SeminormPoint vk K, w.R = ⊤ ∧ w.HasCenter O ∧ ∀ x, x ∈ O ↔ w.v x ≤ 1 := by
  obtain ⟨w, hw⟩ := Desingularization.SemistableReduction.LevelSubrings.RankOneValuation.exists_real_valuation_mem_iff_le_one O hO.1 hO.2.1 hO.2.2
  have fin : ∀ (t : ℝ) (ht : 0 < t) (htr : (∀ c : k, ((w (algebraMap k K c) : ℝ)) ^ t = ((vk c : ℝ≥0) : ℝ)) ∨
      ∀ c : k, c ≠ 0 → ((w (algebraMap k K c) : ℝ)) ^ t = 1),
      ∃ P : SeminormPoint vk K, P.R = ⊤ ∧ P.HasCenter O ∧ ∀ x, x ∈ O ↔ P.v x ≤ 1 := by
    intro t ht htr
    have hball : ∀ x, (pointOfValuationRpow w t ht htr).v x ≤ 1 ↔ x ∈ O := fun x => (rpow_le_one_iff w ht x).trans (hw x).symm
    exact ⟨pointOfValuationRpow w t ht htr, rfl, hasCenter_of_subset_unitBall rfl hball subset_rfl fun f hf hu h0 hi => hu ⟨hf, h0, hi⟩,
      fun x => (hball x).symm⟩
  have hwk : ∀ c : k, vk c ≤ 1 → w (algebraMap k K c) ≤ 1 := fun c hc =>
    (hw _).1 (O.algebraMap_mem (⟨c, hc⟩ : vk.integer))
  have hL : ∀ c : k, 1 < vk c → w (algebraMap k K c) ≤ 1 → ∀ d : k, w (algebraMap k K d) ≤ 1 := by
    intro c hc hwc d
    have hc0 : c ≠ 0 := by rintro rfl; simp at hc
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (vk d) hc
    have h1 : vk (d / c ^ n) ≤ 1 := by
      rw [map_div₀, map_pow]; exact div_le_one_of_le₀ hn.le (by positivity)
    have e : algebraMap k K d = algebraMap k K (d / c ^ n) * algebraMap k K c ^ n := by
      rw [← map_pow, ← map_mul, div_mul_cancel₀ _ (pow_ne_zero n hc0)]
    rw [e, map_mul, map_pow]
    exact mul_le_one' (hwk _ h1) (pow_le_one' hwc n)
  set π := Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk with hπ
  have hπ0 : π ≠ 0 := Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ne
  have hπ1 : vk π < 1 := Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.lt
  have hπinv : 1 < vk π⁻¹ := by
    rw [map_inv₀]; exact one_lt_inv₀ ((Valuation.pos_iff vk).2 hπ0) |>.2 hπ1
  have hwπ0 : w (algebraMap k K π) ≠ 0 := by rw [Ne, w.zero_iff]; exact (map_ne_zero _).2 hπ0
  rcases (hwk π hπ1.le).lt_or_eq with hlt | heq
  · have hE : ∀ d : k, w (algebraMap k K d) ≤ 1 ↔ vk d ≤ 1 := by
      refine fun d => ⟨fun hd => ?_, hwk d⟩
      by_contra hvd
      have h := hL d (not_le.1 hvd) hd π⁻¹
      rw [map_inv₀, map_inv₀] at h
      exact absurd h (not_le.2 (one_lt_inv₀ (pos_iff_ne_zero.2 hwπ0) |>.2 hlt))
    have hvπ : (0 : ℝ) < (vk π : ℝ) := by exact_mod_cast (Valuation.pos_iff vk).2 hπ0
    have hwπ : (0 : ℝ) < (w (algebraMap k K π) : ℝ) := by exact_mod_cast pos_iff_ne_zero.2 hwπ0
    set a := Real.log (vk π : ℝ) with ha
    set b := Real.log (w (algebraMap k K π) : ℝ) with hb
    have ha0 : a < 0 := Real.log_neg hvπ (by exact_mod_cast hπ1)
    have hb0 : b < 0 := Real.log_neg hwπ (by exact_mod_cast hlt)
    refine fin (a / b) (div_pos_of_neg_of_neg ha0 hb0) (Or.inl fun c => ?_)
    by_cases hc0 : c = 0
    · subst hc0; simp [Real.zero_rpow (div_pos_of_neg_of_neg ha0 hb0).ne']
    have hvc : (0 : ℝ) < (vk c : ℝ) := by exact_mod_cast (Valuation.pos_iff vk).2 hc0
    have hwc0 : w (algebraMap k K c) ≠ 0 := by rw [Ne, w.zero_iff]; exact (map_ne_zero _).2 hc0
    have hwc : (0 : ℝ) < (w (algebraMap k K c) : ℝ) := by exact_mod_cast pos_iff_ne_zero.2 hwc0
    have hrat := mul_eq_mul_of_forall_int_nat_le_zero_iff (α := Real.log (vk c : ℝ)) (β := Real.log (w (algebraMap k K c) : ℝ)) ha0 hb0 (by
      intro m n hn
      set d : k := c ^ n * π ^ (-m) with hd
      have hvd : Real.log (vk d : ℝ) = n * Real.log (vk c : ℝ) - m * a := by
        rw [hd, map_mul, map_pow, map_zpow₀, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_zpow,
          Real.log_mul (pow_ne_zero n hvc.ne') (zpow_ne_zero _ hvπ.ne'), Real.log_pow, Real.log_zpow]
        push_cast; ring
      have hwd : Real.log (w (algebraMap k K d) : ℝ) = n * Real.log (w (algebraMap k K c) : ℝ) - m * b := by
        rw [hd, map_mul, map_pow, map_zpow₀, map_mul, map_pow, map_zpow₀, NNReal.coe_mul, NNReal.coe_pow,
          NNReal.coe_zpow, Real.log_mul (pow_ne_zero n hwc.ne') (zpow_ne_zero _ hwπ.ne'), Real.log_pow, Real.log_zpow]
        push_cast; ring
      have hd0 : d ≠ 0 := mul_ne_zero (pow_ne_zero n hc0) (zpow_ne_zero _ hπ0)
      have hvdp : (0 : ℝ) < (vk d : ℝ) := by exact_mod_cast (Valuation.pos_iff vk).2 hd0
      have hwd0 : w (algebraMap k K d) ≠ 0 := by rw [Ne, w.zero_iff]; exact (map_ne_zero _).2 hd0
      have hwdp : (0 : ℝ) < (w (algebraMap k K d) : ℝ) := by exact_mod_cast pos_iff_ne_zero.2 hwd0
      rw [← hvd, ← hwd, ← Real.log_one, Real.log_le_log_iff hvdp one_pos, Real.log_le_log_iff hwdp one_pos]
      have := hE d
      constructor
      · intro h1; exact_mod_cast this.2 (by exact_mod_cast h1)
      · intro h1; exact_mod_cast this.1 (by exact_mod_cast h1))
    rw [Real.rpow_def_of_pos hwc]
    have e : Real.log (w (algebraMap k K c) : ℝ) * (a / b) = Real.log (vk c : ℝ) := by
      rw [mul_div_assoc', hrat, mul_div_assoc, div_self hb0.ne, mul_one]
    rw [e, Real.exp_log hvc]
  · have hall : ∀ d : k, w (algebraMap k K d) ≤ 1 := hL π⁻¹ hπinv (by rw [map_inv₀, map_inv₀, heq, inv_one])
    refine fin 1 one_pos (Or.inr fun c hc => ?_)
    have h1 := hall c
    have h2 := hall c⁻¹
    have hwc0 : w (algebraMap k K c) ≠ 0 := by rw [Ne, w.zero_iff]; exact (map_ne_zero _).2 hc
    rw [map_inv₀, map_inv₀, inv_le_one₀ (pos_iff_ne_zero.2 hwc0)] at h2
    rw [le_antisymm h1 h2]; simp

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ValuativeTest
