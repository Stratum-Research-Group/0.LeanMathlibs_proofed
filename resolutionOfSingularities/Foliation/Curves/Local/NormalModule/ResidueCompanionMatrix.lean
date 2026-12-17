import Foliation.Curves.Local.NormalModule.ConnectionOnNormalModuleStatements
import Foliation.Curves.Local.BoundedCase.CompanionMatrix

universe u

namespace Foliation.Curves.Local.NormalModule

open Derivations

noncomputable section

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

section Resid

variable (hk1 : ∀ c ∈ residueCoordAlgClosure F, c ≠ 0 → ‖c‖ = 1)
variable (hk2 : ∀ a : Ω, ‖a‖ ≤ 1 → ∃ c ∈ residueCoordAlgClosure F, ‖a - c‖ < 1)
include hk1

theorem residueInKappa_eq_of_mem_of_close {a c : Ω} (hc : c ∈ residueCoordAlgClosure F) (hac : ‖a - c‖ < 1) : residueInKappa F a = c := by
  have hex : ∃ c ∈ residueCoordAlgClosure F, ‖a - c‖ < 1 := ⟨c, hc, hac⟩
  unfold residueInKappa
  rw [dif_pos hex]
  obtain ⟨hc', hac'⟩ := hex.choose_spec
  by_contra hne
  have hmem : hex.choose - c ∈ residueCoordAlgClosure F := sub_mem hc' hc
  have h1 := hk1 _ hmem (sub_ne_zero.mpr hne)
  have : ‖hex.choose - c‖ < 1 := by
    have e : hex.choose - c = (a - c) + -(a - hex.choose) := by ring
    rw [e]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) ?_
    rw [norm_neg]; exact max_lt hac hac'
  linarith

include hk2 in
theorem residueInKappa_spec {a : Ω} (ha : ‖a‖ ≤ 1) : residueInKappa F a ∈ residueCoordAlgClosure F ∧ ‖a - residueInKappa F a‖ < 1 := by
  obtain ⟨c, hc, hac⟩ := hk2 a ha
  rw [residueInKappa_eq_of_mem_of_close hk1 hc hac]
  exact ⟨hc, hac⟩

include hk2 in
theorem residueInKappa_eq_of_close {a b : Ω} (hb : ‖b‖ ≤ 1) (hab : ‖a - b‖ < 1) :
    residueInKappa F a = residueInKappa F b := by
  obtain ⟨hr, hbr⟩ := residueInKappa_spec hk1 hk2 hb
  refine residueInKappa_eq_of_mem_of_close hk1 hr ?_
  have e : a - residueInKappa F b = (a - b) + (b - residueInKappa F b) := by ring
  rw [e]
  exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hab hbr)

theorem residueInKappa_of_mem {c : Ω} (hc : c ∈ residueCoordAlgClosure F) : residueInKappa F c = c :=
  residueInKappa_eq_of_mem_of_close hk1 hc (by simp)

include hk2 in
theorem residueInKappa_neg {a : Ω} (ha : ‖a‖ ≤ 1) : residueInKappa F (-a) = -residueInKappa F a := by
  obtain ⟨hr, har⟩ := residueInKappa_spec hk1 hk2 ha
  refine residueInKappa_eq_of_mem_of_close hk1 (neg_mem hr) ?_
  have e : -a - -residueInKappa F a = -(a - residueInKappa F a) := by ring
  rw [e, norm_neg]; exact har

include hk2 in
theorem residueInKappa_eq_zero_iff {a : Ω} (ha : ‖a‖ ≤ 1) : residueInKappa F a = 0 ↔ ‖a‖ < 1 := by
  constructor
  · intro h
    have := (residueInKappa_spec hk1 hk2 ha).2
    rwa [h, sub_zero] at this
  · intro h
    exact residueInKappa_eq_of_mem_of_close hk1 (zero_mem _) (by simpa using h)

end Resid

theorem nu_xpow_of_mem_divisibleValueGroup (hF : F.IsMonomialFrame) {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) : addVal (F.valuePow γ) = (γ : EReal) := by
  rw [nu_eq_neg_log_norm' (hF.valuePow_ne_zero γ hγ)]
  have := hF.addValReal_valuePow γ hγ
  unfold addValReal at this
  rw [this]

theorem xpow_zero_eq_one' (hF : F.IsMonomialFrame) : F.valuePow 0 = 1 := by
  have h0 : (0 : ℝ) ∈ divisibleValueGroup K := zero_mem _
  have h := hF.valuePow_add 0 h0 0 h0
  rw [add_zero] at h
  have hne := hF.valuePow_ne_zero 0 h0
  have : F.valuePow 0 * (F.valuePow 0 - 1) = 0 := by rw [mul_sub, mul_one, ← h, sub_self]
  rcases mul_eq_zero.mp this with h1 | h1
  · exact absurd h1 hne
  · exact sub_eq_zero.mp h1

theorem int_mul_mem_divisibleValueGroup {s0 : ℝ} (hs0 : s0 ∈ divisibleValueGroup K) (m : ℤ) : (m : ℝ) * s0 ∈ divisibleValueGroup K := by
  have := (divisibleValueGroup K).smul_mem (m : ℚ) hs0
  rwa [Rat.smul_def, Rat.cast_intCast] at this

theorem zero_lt_add_neg_coe_iff {x : EReal} (hx : x ≠ ⊥) (a : ℝ) :
    0 < x + ((-a : ℝ) : EReal) ↔ (a : EReal) < x := by
  induction x using EReal.rec with
  | bot => exact absurd rfl hx
  | top => simp
  | coe x =>
    rw [← EReal.coe_add, EReal.coe_pos, EReal.coe_lt_coe_iff]
    constructor <;> intro h <;> linarith

theorem zero_le_add_neg_coe_iff {x : EReal} (hx : x ≠ ⊥) (a : ℝ) :
    0 ≤ x + ((-a : ℝ) : EReal) ↔ (a : EReal) ≤ x := by
  induction x using EReal.rec with
  | bot => exact absurd rfl hx
  | top => simp
  | coe x =>
    rw [← EReal.coe_add, EReal.coe_nonneg, EReal.coe_le_coe_iff]
    constructor <;> intro h <;> linarith

theorem companion_eq_linearAlgebra_companion {n : ℕ} (a : Fin n → Ω) :
    companion a = BoundedCase.companion a := by
  ext i j
  simp only [companion, BoundedCase.companion, Matrix.of_apply]
  have hi := i.isLt
  split_ifs <;> first | rfl | omega

namespace DenseBlockData

variable (S : DenseBlockData F)

theorem nu_coeff_mul_xpow_nonneg (hF : F.IsMonomialFrame) {n : ℕ} (α : Fin n → Ω) {s0 : ℝ} (hs0 : s0 ∈ divisibleValueGroup K)
    (hss : (s0 : EReal) ≤ newtonSlopeOfCoeffs α) (q : Fin n) :
    0 ≤ addVal (α q * F.valuePow (-(((n : ℝ) - q) * s0))) := by
  have hg : -(((n : ℝ) - q) * s0) ∈ divisibleValueGroup K := by
    have := int_mul_mem_divisibleValueGroup hs0 (-((n : ℤ) - (q : ℕ)))
    push_cast at this
    convert this using 1; ring
  rw [nu_mul, nu_xpow_of_mem_divisibleValueGroup hF hg]
  exact (mul_le_of_le_newtonSlope n (fun q => addVal (α q)) s0 hss q).2

theorem residueNormalizedCoeffs_eq_zero_iff (hL1 : MonomialExpansionFacts K F) (hF : F.IsMonomialFrame) {n : ℕ} (α : Fin n → Ω) {s0 : ℝ}
    (hs0 : s0 ∈ divisibleValueGroup K) (hss : (s0 : EReal) ≤ newtonSlopeOfCoeffs α) (q : Fin n) :
    residueNormalizedCoeffs F α s0 q = 0 ↔ ((((n : ℝ) - q) * s0 : ℝ) : EReal) < addVal (α q) := by
  have hnn := nu_coeff_mul_xpow_nonneg hF α hs0 hss q
  unfold residueNormalizedCoeffs
  rw [residueInKappa_eq_zero_iff hL1.1 hL1.2.1 (zero_le_nu_iff.mp hnn), ← zero_lt_nu_iff]
  have hg : -(((n : ℝ) - q) * s0) ∈ divisibleValueGroup K := by
    have := int_mul_mem_divisibleValueGroup hs0 (-((n : ℤ) - (q : ℕ)))
    push_cast at this
    convert this using 1; ring
  rw [nu_mul, nu_xpow_of_mem_divisibleValueGroup hF hg]
  exact zero_lt_add_neg_coe_iff (nu_ne_bot _) _

theorem residue_matrix_eq_companion_and_nilpotent_iff (hL1 : MonomialExpansionFacts K F) : S.ResidueCompanionNilpotentIff := by
  intro hstd α zd C s0 M σ etaF hc2 hs0 hss hrho hC hσ hB hBa hev hM
  have hF : F.IsMonomialFrame := hstd.standard.2
  have hk1 := hL1.1
  have hk2 := hL1.2.1
  have hna : (0 : ℝ) ≤ (S.trdeg : ℝ) * |s0| := mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)

  have hrm : M - (S.trdeg : ℝ) * |s0| ≤ S.minDenseExponent zd := by
    unfold minDenseExponent
    rw [dif_pos (by omega)]
    refine Finset.le_inf' _ _ (fun i _ => ?_)
    rw [hrho i]
    have hi : ((i : ℕ) : ℝ) + 1 ≤ S.trdeg := by exact_mod_cast i.isLt
    have h0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
    have ha := abs_nonneg s0
    have h1 := neg_abs_le s0
    nlinarith

  have he1 : ∀ i q, ((M - lossBound S.trdeg s0 C etaF : ℝ) : EReal) ≤
      addVal (S.denseEval zd C (S.approxConnectionEntry zd i q) - S.approxConnectionEntry zd i q) := fun i q =>
    le_trans (EReal.coe_le_coe_iff.mpr (by unfold lossBound; linarith)) (hev i q)
  have he2 : ∀ i q, ((M - lossBound S.trdeg s0 C etaF : ℝ) : EReal) ≤ addVal (S.approxConnectionEntry zd i q - S.connectionEntry i q) := fun i q =>
    le_trans (EReal.coe_le_coe_iff.mpr (by unfold lossBound; linarith)) (hBa i q)

  have hY : ∀ i q : Fin S.trdeg, 0 < addVal (S.normalizedEvalConnection zd C s0 i q -
      F.valuePow (((q : ℝ) - i - 1) * s0) * companion α i q) := by
    intro i q
    have hg : ((q : ℝ) - i - 1) * s0 ∈ divisibleValueGroup K := by
      have := int_mul_mem_divisibleValueGroup hs0 (((q : ℕ) : ℤ) - (i : ℕ) - 1)
      push_cast at this
      exact this
    have := pos_nu_mul_add_add S.trdeg s0 (M - lossBound S.trdeg s0 C etaF) i q i.isLt q.isLt hM
      (F.valuePow (((q : ℝ) - i - 1) * s0)) _ _ _ (nu_xpow_of_mem_divisibleValueGroup hF hg) (he1 i q) (he2 i q) (hB i q)
    convert this using 2
    unfold normalizedEvalConnection
    ring

  have hZ : ∀ i q : Fin S.trdeg,
      0 ≤ addVal (F.valuePow (((q : ℝ) - i - 1) * s0) * companion α i q) ∧
      residueInKappa F (F.valuePow (((q : ℝ) - i - 1) * s0) * companion α i q) =
        companion (residueNormalizedCoeffs F α s0) i q := by
    intro i q
    by_cases h : (i : ℕ) + 1 < S.trdeg
    · simp only [companion, if_pos h]
      by_cases hq : (q : ℕ) = (i : ℕ) + 1
      · rw [if_pos hq, mul_one]
        have h0 : ((q : ℝ) - i - 1) * s0 = 0 := by
          have : (q : ℝ) = (i : ℝ) + 1 := by exact_mod_cast hq
          rw [this]; ring
        rw [h0, xpow_zero_eq_one' hF, nu_one]
        exact ⟨le_rfl, residueInKappa_of_mem hk1 (one_mem _)⟩
      · rw [if_neg hq, mul_zero, nu_zero_eq_top]
        exact ⟨le_top, residueInKappa_of_mem hk1 (zero_mem _)⟩
    · simp only [companion, if_neg h]
      have hi : ((i : ℕ) : ℝ) + 1 = S.trdeg := by
        have := i.isLt
        exact_mod_cast (by omega : (i : ℕ) + 1 = S.trdeg)
      have harg : ((q : ℝ) - i - 1) * s0 = -(((S.trdeg : ℝ) - q) * s0) := by
        rw [← hi]; ring
      rw [harg]
      have hy : F.valuePow (-(((S.trdeg : ℝ) - q) * s0)) * -α q =
          -(α q * F.valuePow (-(((S.trdeg : ℝ) - q) * s0))) := by ring
      have hnn := nu_coeff_mul_xpow_nonneg hF α hs0 hss q
      rw [hy, nu_neg_eq_nu]
      refine ⟨hnn, ?_⟩
      rw [residueInKappa_neg hk1 hk2 (zero_le_nu_iff.mp hnn)]
      rfl
  have hH0 : ∀ i q, 0 ≤ addVal (S.normalizedEvalConnection zd C s0 i q) := by
    intro i q
    have e : S.normalizedEvalConnection zd C s0 i q = (S.normalizedEvalConnection zd C s0 i q - F.valuePow (((q : ℝ) - i - 1) * s0) * companion α i q) +
        F.valuePow (((q : ℝ) - i - 1) * s0) * companion α i q := by ring
    rw [e]
    exact le_nu_add (le_of_lt (hY i q)) (hZ i q).1
  have hHbar : S.residueConnectionMatrix zd C s0 = companion (residueNormalizedCoeffs F α s0) := by
    funext i q
    show residueInKappa F (S.normalizedEvalConnection zd C s0 i q) = _
    rw [residueInKappa_eq_of_close hk1 hk2 (zero_le_nu_iff.mp (hZ i q).1) (zero_lt_nu_iff.mp (hY i q))]
    exact (hZ i q).2
  refine ⟨hH0, fun i q => ?_, hHbar, ?_⟩
  · have := residueInKappa_spec hk1 hk2 (zero_le_nu_iff.mp (hH0 i q))
    exact ⟨this.1, zero_lt_nu_iff.mpr this.2⟩
  ·
    rw [hHbar, companion_eq_linearAlgebra_companion, BoundedCase.isNilpotent_companion_iff]
    have hzero : residueNormalizedCoeffs F α s0 = 0 ↔ (s0 : EReal) < newtonSlopeOfCoeffs α := by
      rw [funext_iff]
      simp only [Pi.zero_apply]
      show _ ↔ (s0 : EReal) < newtonSlope S.trdeg (fun q => addVal (α q))
      rw [← forall_mul_lt_iff_lt_newtonSlope]
      exact forall_congr' fun q => residueNormalizedCoeffs_eq_zero_iff hL1 hF α hs0 hss q
    rw [hzero, not_lt]
    constructor
    · intro h; exact le_antisymm h hss
    · intro h; exact h.le

end DenseBlockData

end

end Foliation.Curves.Local.NormalModule
