import Foliation.Curves.Local.NormalModule.ResidueCompanionMatrix
import Foliation.Curves.Local.Derivations.ChartCoordinates
import Foliation.Curves.Local.Derivations.RelativeAlgebraicClosure

universe u

namespace Foliation.Curves.Local.NormalModule

open Derivations

noncomputable section

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

namespace DenseBlockData

variable (S : DenseBlockData F)

theorem mem_henselizationIn_of_mem (C : Set Ω) {x : Ω} (hx : x ∈ C) : x ∈ (henselizationIn k C : Set Ω) := by
  show x ∈ sInf {H : Subalgebra k Ω | C ⊆ H ∧ IsDominatedHenselianSubring H}
  exact Algebra.mem_sInf.2 fun _ hp => hp.1 hx

theorem blockEvaluation_xpow_mul (hstd : S.IsStandard) (zd : BlockData Ω S.trdeg) {d : ℝ} (hd : d ∈ divisibleValueGroup K) (hd0 : 0 ≤ d)
    {y : Ω} (hy : y ∈ S.denseHenselAlgebra zd) :
    blockEvaluation F S.towerTopField S.denseBlock zd (F.valuePow d * y) = F.valuePow d * blockEvaluation F S.towerTopField S.denseBlock zd y := by
  have hF : F.IsMonomialFrame := hstd.standard.2
  have hxL : F.valuePow d ∈ S.towerTopField :=
    (isBaseField_L_of_isTower hF hstd.tower_maxThick.1 S.tower.numBlocks).2.1 (xpow_mem_frameFieldAlgClosure hF hd)
  have hxn : ‖F.valuePow d‖ ≤ 1 := by
    apply zero_le_nu_iff.mp
    rw [nu_xpow_of_mem_divisibleValueGroup hF hd]
    exact_mod_cast hd0
  have hxO : F.valuePow d ∈ normLeOneIn S.towerTopField := ⟨hxL, hxn⟩
  have hxA : F.valuePow d ∈ blockHenselization F S.towerTopField S.denseBlock zd := mem_henselizationIn_of_mem _ (Or.inl hxO)
  have hyA : y ∈ blockHenselization F S.towerTopField S.denseBlock zd := hy
  unfold blockEvaluation localEvaluation
  split_ifs with h
  · obtain ⟨-, hid, -, hmul, -⟩ := h.choose_spec
    rw [(hmul _ hxA _ hyA).2, hid _ hxO hxA]
  · rfl

theorem denseEval_indep_exponent_of_le (hstd : S.IsStandard) (zd : BlockData Ω S.trdeg) {C C' : ℝ} {h : Ω} (hC : C ∈ divisibleValueGroup K)
    (hC' : C' ∈ divisibleValueGroup K) (hle : C ≤ C') (h1 : F.valuePow C * h ∈ S.denseHenselAlgebra zd) :
    S.denseEval zd C' h = S.denseEval zd C h := by
  have hF : F.IsMonomialFrame := hstd.standard.2
  have hd : C' - C ∈ divisibleValueGroup K := sub_mem hC' hC
  have e1 : F.valuePow C' * h = F.valuePow (C' - C) * (F.valuePow C * h) := by
    rw [← mul_assoc, ← hF.valuePow_add _ hd _ hC, sub_add_cancel]
  have e2 : F.valuePow (-C') * F.valuePow (C' - C) = F.valuePow (-C) := by
    rw [← hF.valuePow_add _ (neg_mem hC') _ hd]
    congr 1; ring
  unfold denseEval
  rw [e1, S.blockEvaluation_xpow_mul hstd zd hd (sub_nonneg.mpr hle) h1, ← mul_assoc, e2]

theorem denseEval_indep_exponent (hstd : S.IsStandard) (zd : BlockData Ω S.trdeg) {C C' : ℝ} {h : Ω} (hC : C ∈ divisibleValueGroup K)
    (hC' : C' ∈ divisibleValueGroup K) (h1 : F.valuePow C * h ∈ S.denseHenselAlgebra zd) (h2 : F.valuePow C' * h ∈ S.denseHenselAlgebra zd) :
    S.denseEval zd C h = S.denseEval zd C' h := by
  rcases le_total C C' with hle | hle
  · exact (S.denseEval_indep_exponent_of_le hstd zd hC hC' hle h1).symm
  · exact S.denseEval_indep_exponent_of_le hstd zd hC' hC hle h2

theorem normalizedEvalConnection_indep_exponent (hstd : S.IsStandard) (zd : BlockData Ω S.trdeg) {Cev Cev' s0 : ℝ} (hC : Cev ∈ divisibleValueGroup K)
    (hC' : Cev' ∈ divisibleValueGroup K) (h1 : ∀ i q, F.valuePow Cev * S.approxConnectionEntry zd i q ∈ S.denseHenselAlgebra zd)
    (h2 : ∀ i q, F.valuePow Cev' * S.approxConnectionEntry zd i q ∈ S.denseHenselAlgebra zd) (i q : Fin S.trdeg) :
    S.normalizedEvalConnection zd Cev s0 i q = S.normalizedEvalConnection zd Cev' s0 i q := by
  unfold normalizedEvalConnection
  rw [S.denseEval_indep_exponent hstd zd hC hC' (h1 i q) (h2 i q)]

theorem residueConnectionMatrix_indep_exponent (hstd : S.IsStandard) (zd : BlockData Ω S.trdeg) {Cev Cev' s0 : ℝ} (hC : Cev ∈ divisibleValueGroup K)
    (hC' : Cev' ∈ divisibleValueGroup K) (h1 : ∀ i q, F.valuePow Cev * S.approxConnectionEntry zd i q ∈ S.denseHenselAlgebra zd)
    (h2 : ∀ i q, F.valuePow Cev' * S.approxConnectionEntry zd i q ∈ S.denseHenselAlgebra zd) :
    S.residueConnectionMatrix zd Cev s0 = S.residueConnectionMatrix zd Cev' s0 := by
  funext i q
  show residueInKappa F (S.normalizedEvalConnection zd Cev s0 i q) = residueInKappa F (S.normalizedEvalConnection zd Cev' s0 i q)
  rw [S.normalizedEvalConnection_indep_exponent hstd zd hC hC' h1 h2 i q]

def ResidueConnectionBound : Prop :=
  S.IsStandard →
  ∀ (α : Fin S.trdeg → Ω) (zd : BlockData Ω S.trdeg) (C Cev s0 M σ etaF : ℝ),
    1 ≤ S.trdeg → s0 ∈ divisibleValueGroup K → (s0 : EReal) ≤ newtonSlopeOfCoeffs α →
    (∀ i : Fin S.trdeg, zd.radius i = M + (i : ℝ) * s0) → 0 ≤ C → σ ≤ etaF →
    Cev ∈ divisibleValueGroup K → 0 ≤ Cev → (∀ i q, F.valuePow Cev * S.approxConnectionEntry zd i q ∈ S.denseHenselAlgebra zd) →
    (∀ i q, ((gapBound S.trdeg s0 : ℝ) : EReal) < addVal (S.connectionEntry i q - companion α i q)) →
    (∀ i q, ((S.minDenseExponent zd - etaF - C : ℝ) : EReal) ≤ addVal (S.approxConnectionEntry zd i q - S.connectionEntry i q)) →
    (∀ i q, ((S.minDenseExponent zd - 2 * C - σ : ℝ) : EReal) ≤
      addVal (S.denseEval zd Cev (S.approxConnectionEntry zd i q) - S.approxConnectionEntry zd i q)) →
    (S.trdeg : ℝ) * |s0| < M - lossBound S.trdeg s0 C etaF →
    (∀ i q, 0 ≤ addVal (S.normalizedEvalConnection zd Cev s0 i q)) ∧
    (∀ i q, S.residueConnectionMatrix zd Cev s0 i q ∈ residueCoordAlgClosure F ∧ 0 < addVal (S.normalizedEvalConnection zd Cev s0 i q - S.residueConnectionMatrix zd Cev s0 i q)) ∧
    S.residueConnectionMatrix zd Cev s0 = companion (residueNormalizedCoeffs F α s0) ∧
    (¬ IsNilpotent (S.residueConnectionMatrix zd Cev s0) ↔ newtonSlopeOfCoeffs α = (s0 : EReal))

theorem residueConnectionBound_of_evExponent (hL1 : MonomialExpansionFacts K F) (hstd : S.IsStandard)
    (α : Fin S.trdeg → Ω) (zd : BlockData Ω S.trdeg) (C Cev s0 M σ etaF : ℝ)
    (hc2 : 1 ≤ S.trdeg) (hs0 : s0 ∈ divisibleValueGroup K) (hss : (s0 : EReal) ≤ newtonSlopeOfCoeffs α)
    (hrho : ∀ i : Fin S.trdeg, zd.radius i = M + (i : ℝ) * s0) (hC : 0 ≤ C) (hσ : σ ≤ etaF)
    (hB : ∀ i q, ((gapBound S.trdeg s0 : ℝ) : EReal) < addVal (S.connectionEntry i q - companion α i q))
    (hBa : ∀ i q, ((S.minDenseExponent zd - etaF - C : ℝ) : EReal) ≤ addVal (S.approxConnectionEntry zd i q - S.connectionEntry i q))
    (hev : ∀ i q, ((S.minDenseExponent zd - 2 * C - σ : ℝ) : EReal) ≤
      addVal (S.denseEval zd Cev (S.approxConnectionEntry zd i q) - S.approxConnectionEntry zd i q))
    (hM : (S.trdeg : ℝ) * |s0| < M - lossBound S.trdeg s0 C etaF) :
    (∀ i q, 0 ≤ addVal (S.normalizedEvalConnection zd Cev s0 i q)) ∧
    (∀ i q, S.residueConnectionMatrix zd Cev s0 i q ∈ residueCoordAlgClosure F ∧ 0 < addVal (S.normalizedEvalConnection zd Cev s0 i q - S.residueConnectionMatrix zd Cev s0 i q)) ∧
    S.residueConnectionMatrix zd Cev s0 = companion (residueNormalizedCoeffs F α s0) ∧
    (¬ IsNilpotent (S.residueConnectionMatrix zd Cev s0) ↔ newtonSlopeOfCoeffs α = (s0 : EReal)) := by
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
      addVal (S.denseEval zd Cev (S.approxConnectionEntry zd i q) - S.approxConnectionEntry zd i q) := fun i q =>
    le_trans (EReal.coe_le_coe_iff.mpr (by unfold lossBound; linarith)) (hev i q)
  have he2 : ∀ i q, ((M - lossBound S.trdeg s0 C etaF : ℝ) : EReal) ≤ addVal (S.approxConnectionEntry zd i q - S.connectionEntry i q) := fun i q =>
    le_trans (EReal.coe_le_coe_iff.mpr (by unfold lossBound; linarith)) (hBa i q)

  have hY : ∀ i q : Fin S.trdeg, 0 < addVal (S.normalizedEvalConnection zd Cev s0 i q -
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
  have hH0 : ∀ i q, 0 ≤ addVal (S.normalizedEvalConnection zd Cev s0 i q) := by
    intro i q
    have e : S.normalizedEvalConnection zd Cev s0 i q = (S.normalizedEvalConnection zd Cev s0 i q - F.valuePow (((q : ℝ) - i - 1) * s0) * companion α i q) +
        F.valuePow (((q : ℝ) - i - 1) * s0) * companion α i q := by ring
    rw [e]
    exact le_nu_add (le_of_lt (hY i q)) (hZ i q).1
  have hHbar : S.residueConnectionMatrix zd Cev s0 = companion (residueNormalizedCoeffs F α s0) := by
    funext i q
    show residueInKappa F (S.normalizedEvalConnection zd Cev s0 i q) = _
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

theorem residueConnectionBound_of_c1L1 (hL1 : MonomialExpansionFacts K F) : S.ResidueConnectionBound := by
  intro hstd α zd C Cev s0 M σ etaF hc2 hs0 hss hrho hC hσ _hCev _hCev0 _hguard hB hBa hev hM
  exact S.residueConnectionBound_of_evExponent hL1 hstd α zd C Cev s0 M σ etaF hc2 hs0 hss hrho hC hσ hB hBa hev hM

theorem residueCompanionNilpotentIff_of_c1L1 (hL1 : MonomialExpansionFacts K F) : S.ResidueCompanionNilpotentIff := by
  intro hstd α zd C s0 M σ etaF hc2 hs0 hss hrho hC hσ hB hBa hev hM
  exact S.residueConnectionBound_of_evExponent hL1 hstd α zd C C s0 M σ etaF hc2 hs0 hss hrho hC hσ hB hBa hev hM

example (c2 : ℕ) (s0 C etaF : ℝ) : ∃ M : ℝ, (c2 : ℝ) * |s0| < M - lossBound c2 s0 C etaF :=
  ⟨(c2 : ℝ) * |s0| + lossBound c2 s0 C etaF + 1, by linarith⟩

example (hstd : S.IsStandard) (zd : BlockData Ω S.trdeg) (h : ∀ i q, S.approxConnectionEntry zd i q ∈ S.denseHenselAlgebra zd) :
    (0 : ℝ) ∈ divisibleValueGroup K ∧ (0 : ℝ) ≤ 0 ∧ ∀ i q, F.valuePow 0 * S.approxConnectionEntry zd i q ∈ S.denseHenselAlgebra zd := by
  refine ⟨zero_mem _, le_rfl, fun i q => ?_⟩
  rw [xpow_zero_eq_one' hstd.standard.2, one_mul]
  exact h i q

end DenseBlockData

end

end Foliation.Curves.Local.NormalModule
