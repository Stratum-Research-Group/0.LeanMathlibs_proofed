import Foliation.AllRanks.Local.TerminalCase.AdaptedDerivationDenseCase

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Foliation.Curves.Local.Derivations Foliation.AllRanks.Local.DenseDecomposition Foliation.AllRanks.Local.DenseDecomposition Foliation.AllRanks.Local.Statement Foliation.AllRanks.Local.TerminalCase.Statement Foliation.Statement

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem norm_sub_div_valuePow_lt_one (hF : F.IsMonomialFrame) {y a : Ω} {ρ : ℝ} (hρ : ρ ∈ divisibleValueGroup K) (h : ((ρ : ℝ) : EReal) < addVal (y - a)) :
    ‖(y - a) / F.valuePow ρ‖ < 1 := by
  by_cases h0 : y - a = 0
  · rw [h0, zero_div, norm_zero]; exact one_pos
  unfold addVal at h
  rw [if_neg h0, EReal.coe_lt_coe_iff] at h
  have hp : 0 < ‖y - a‖ := norm_pos_iff.2 h0
  have h1 : ‖y - a‖ < Real.exp (-ρ) := by
    rw [← Real.log_lt_iff_lt_exp hp]; linarith
  rw [norm_div, Foliation.Curves.Local.BoundedCase.norm_xpow_eq_exp hF hρ, div_lt_one (Real.exp_pos _)]
  exact h1

theorem norm_valuePow_mul_le_one (hF : F.IsMonomialFrame) {C : ℝ} (hC : C ∈ divisibleValueGroup K) {h : Ω} (hh : ((-C : ℝ) : EReal) ≤ addVal h) :
    ‖F.valuePow C * h‖ ≤ 1 := by
  by_cases h0 : h = 0
  · rw [h0, mul_zero, norm_zero]; exact zero_le_one
  unfold addVal at hh
  rw [if_neg h0, EReal.coe_le_coe_iff] at hh
  have hp : 0 < ‖h‖ := norm_pos_iff.2 h0
  have h1 : ‖h‖ ≤ Real.exp C := by
    rw [← Real.log_le_iff_le_exp hp]; linarith
  rw [norm_mul, Foliation.Curves.Local.BoundedCase.norm_xpow_eq_exp hF hC]
  calc Real.exp (-C) * ‖h‖ ≤ Real.exp (-C) * Real.exp C := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; simp

theorem le_derivationOrderOn_sub_sharpDerivationFn (hstd : IsStandardFramedSetup K F) (S3 : Foliation.Curves.Local.NormalModule.DenseBlockData F) (hDF : IsStandardDenseData S3) (hL1 : S3.IsInfiniteBreadthBlock) (C : ℝ)
    (zd : BlockData Ω S3.trdeg) (cc : TowerChart F S3.towerSnocDense) (hCB : S3.IsCoeffBound C) (hAdm : S3.IsAdmissibleChart C C zd cc)
    (D0 : Derivation k Ω Ω) (hD : ∀ a : algClosureInCompletion K, ((S3.derivation a : algClosureInCompletion K) : Ω) = D0 a) (τ : ℝ)
    (hτ : τ ≤ S3.minDenseExponent zd - C - 1) (heta : S3.flatChart.totalGap ≤ 1) :
    ((τ : ℝ) : EReal) ≤ derivationOrderOn S3.towerTopField (fun a => D0 a - S3.sharpDerivationFn zd C a) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, hL15, -, -, -, -, -, -, -, -, -⟩ := allStatements_of_std K F hstd
  have hLJ : S3.towerTopField ≤ algClosureInCompletion K := hL1.2.2 ▸ Foliation.Curves.Local.BoundedCase.topField_le_snoc_topField S3.tower S3.denseBlock
  have h6 := (Foliation.AllRanks.Local.DenseDecomposition.sharpDerivationApproximation K F S3 hDF hL1 C zd hCB).2.1 ⟨C, cc, Or.inr rfl, hAdm⟩
  obtain ⟨-, hDh⟩ := extendedDerivation_mem_boundedDerivations_and_eq_on_towerTopField S3 hDF hL15 hLJ
  have heq : (fun a : S3.towerTopField => D0 a - S3.sharpDerivationFn zd C a) = (fun a : S3.towerTopField => S3.extendedDerivation a - S3.sharpDerivationFn zd C a) := by
    funext a
    rw [hDh a]
    unfold Foliation.Curves.Local.NormalModule.DenseBlockData.derivationFn
    rw [Foliation.Curves.Local.BoundedCase.derivationToFun_apply_of_mem _ (hLJ a.2), hD]
  rw [heq]
  refine le_trans ?_ h6
  calc ((τ : ℝ) : EReal) ≤ ((S3.minDenseExponent zd - C - 1 : ℝ) : EReal) := EReal.coe_le_coe_iff.2 hτ
    _ = ((S3.minDenseExponent zd - C : ℝ) : EReal) - 1 := by rw [EReal.coe_sub]; rfl
    _ ≤ ((S3.minDenseExponent zd - C : ℝ) : EReal) - S3.flatChart.totalGap := EReal.sub_le_sub le_rfl heta

theorem sharpDerivationFn_eq_derivationFn_of_towerTopField_eq (hstd : IsStandardFramedSetup K F) (S3 : Foliation.Curves.Local.NormalModule.DenseBlockData F) (hDF : IsStandardDenseData S3) (hLJ : S3.towerTopField = algClosureInCompletion K) (C : ℝ)
    (zd : BlockData Ω S3.trdeg) (hCB : S3.IsCoeffBound C) : ∀ a ∈ S3.towerTopField, S3.sharpDerivationFn zd C a = S3.derivationFn a := by
  classical
  intro a ha
  have hF : F.IsMonomialFrame := hstd.2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hL10, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -⟩ := allStatements_of_std K F hstd
  have hT : S3.tower.IsBlockTower F := hDF.maxThick.1
  have hRf : S3.flatChart.IsTowerChart := hDF.Rf_isChart
  have hDfK : ∀ s, S3.derivationFn s ∈ S3.towerTopField := fun s => hLJ ▸ Foliation.Curves.Local.BoundedCase.derivationToFun_mem S3.derivation s
  have hcoordL : ∀ e, S3.flatChart.coord e ∈ S3.towerTopField := fun e => coord_mem_L_top hstd hT hRf e
  have hfK : ∀ e, S3.coeff e ∈ S3.towerTopField := by
    rintro (i | j | p)
    · exact div_mem (hDfK _) (hcoordL (.inl i))
    · exact hDfK _
    · exact hDfK _
  have hCg : C ∈ divisibleValueGroup K := hCB.1
  have hxC : F.valuePow C ∈ S3.towerTopField := hLJ ▸ hF.valuePow_mem C hCg
  have hev : ∀ e, S3.denseEval zd C (S3.coeff e) = S3.coeff e := by
    intro e
    have hb : F.valuePow C * S3.coeff e ∈ normLeOneIn S3.towerTopField :=
      ⟨mul_mem hxC (hfK e), Foliation.AllRanks.Local.TerminalCase.norm_valuePow_mul_le_one hF hCg (hCB.2.2 _ (Or.inl (Or.inl ⟨.inl e, rfl⟩)))⟩
    have hA : F.valuePow C * S3.coeff e ∈ blockHenselization F S3.towerTopField S3.denseBlock zd := subset_henselizationIn _ (Or.inl hb)
    have hid : blockEvaluation F S3.towerTopField S3.denseBlock zd (F.valuePow C * S3.coeff e) = F.valuePow C * S3.coeff e := by
      unfold blockEvaluation localEvaluation
      split_ifs with h
      · exact h.choose_spec.2.1 _ hb hA
      · rfl
    unfold Foliation.Curves.Local.NormalModule.DenseBlockData.denseEval
    rw [hid, ← mul_assoc, Foliation.Curves.Local.NormalModule.xpow_neg_mul_xpow hF hCg, one_mul]
  obtain ⟨Dl, hDl⟩ := Foliation.AllRanks.Local.TerminalCase.exists_derivation_cast_of_eq hLJ S3.derivation
  have hexp := eq_sum_basisFieldCoeff_smul_basisDerivation hstd hL10 hT hRf Dl
  have h1 : derivationToFun Dl a = ∑ e, ((basisFieldCoeff S3.flatChart Dl e : S3.towerTopField) : Ω) * derivationToFun (S3.flatChart.basisDerivation e) a := by
    conv_lhs => rw [hexp]
    rw [Foliation.Curves.Local.BoundedCase.derivationToFun_sum]
    simp only [Foliation.Curves.Local.BoundedCase.derivationToFun_smul]
  have hDla : ∀ s (hs : s ∈ S3.towerTopField), ((Dl ⟨s, hs⟩ : S3.towerTopField) : Ω) = S3.derivationFn s := fun s hs => hDl ⟨s, hs⟩
  have hcoef : ∀ e, ((basisFieldCoeff S3.flatChart Dl e : S3.towerTopField) : Ω) = S3.coeff e := by
    intro e
    have hm := hcoordL e
    have hcl : coordInTopField S3.flatChart e = ⟨S3.flatChart.coord e, hm⟩ := Subtype.ext (coe_coordInTopField hm)
    rcases e with i | j | p
    · simp only [basisFieldCoeff, Sum.isLeft_inl, if_true, hcl, IntermediateField.coe_div, hDla]
      rfl
    · simp only [basisFieldCoeff, Sum.isLeft_inr, Bool.false_eq_true, if_false, hcl, hDla]
      rfl
    · simp only [basisFieldCoeff, Sum.isLeft_inr, Bool.false_eq_true, if_false, hcl, hDla]
      rfl
  rw [show S3.derivationFn a = derivationToFun Dl a by rw [Foliation.Curves.Local.BoundedCase.derivationToFun_apply_of_mem Dl ha, hDla a ha], h1]
  unfold Foliation.Curves.Local.NormalModule.DenseBlockData.sharpDerivationFn Foliation.Curves.Local.NormalModule.DenseBlockData.basisDerivation
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [hev, hcoef]

end Foliation.AllRanks.Local.TerminalCase
