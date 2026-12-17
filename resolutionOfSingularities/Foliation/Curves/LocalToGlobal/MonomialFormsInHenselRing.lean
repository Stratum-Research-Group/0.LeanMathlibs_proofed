import Foliation.Curves.LocalToGlobal.EvaluationKernel
import Foliation.Curves.LocalToGlobal.ChartParametersDivideX
import Foliation.Curves.LocalToGlobal.RegularParameterNotDivides

universe u

namespace Foliation.Curves.LocalToGlobal

open LocalToGlobal StrictHenselianSetting

open Local.Derivations Local.ThickTowers Local.BoundedCase

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

section

variable {S : StrictHenselianSetting k Ω E}

theorem xpow_add_mem_towerRingZero (hS : S.IsStandard) {c : TowerChart S.frame S.extendedTower} {a b : ℝ} (ha : a ∈ divisibleValueGroup S.residueField)
    (hb : b ∈ divisibleValueGroup S.residueField) (hxa : S.frame.valuePow a ∈ c.stageRing 0) (hxb : S.frame.valuePow b ∈ c.stageRing 0) :
    S.frame.valuePow (a + b) ∈ c.stageRing 0 := by
  rw [hS.frame_standard.2.valuePow_add a ha b hb]; exact (c.stageRing 0).mul_mem hxa hxb

theorem xpow_nsmul_mem_towerRingZero (hS : S.IsStandard) {c : TowerChart S.frame S.extendedTower} {a : ℝ} (ha : a ∈ divisibleValueGroup S.residueField)
    (hxa : S.frame.valuePow a ∈ c.stageRing 0) (n : ℕ) : S.frame.valuePow (n • a) ∈ c.stageRing 0 := by
  induction n with
  | zero => rw [zero_smul, LiftAlgebra.xpow_zero hS]; exact (c.stageRing 0).one_mem
  | succ n ih => rw [succ_nsmul]; exact xpow_add_mem_towerRingZero hS (nsmul_mem ha n) ha ih hxa

theorem abs_mem_divisibleValueGroup_of_mem {v : ℝ} (hv : v ∈ divisibleValueGroup S.residueField) : |v| ∈ divisibleValueGroup S.residueField := by
  rcases abs_choice v with h | h <;> rw [h]
  · exact hv
  · exact (divisibleValueGroup S.residueField).neg_mem hv

theorem exists_unit_mul_X_of_listed (hS : S.IsStandard) {Ch : ExpansionChoices S} (hOK : Ch.IsValid) (h1 : CoefficientFieldLifts S) (hL2 : ValuationRingPreimageHenselian S)
    (hL4 : ScaledHenselizationPassesDown S) (hD5 : ChartScaledHenselizationIsRegular S) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {Cq : Ω → ℝ} {c : TowerChart S.frame S.extendedTower}
    {s0 M γT : ℝ} (hCM : S.IsScaleChoice Ch Cq c s0 M γT) (hMB : S.ChartMeetsRequirements Ch Cq c s0 M γT)
    {s : E} (hs : s ∈ S.strictHenselization) (hev : S.residueEval s ≠ 0) (hl : s / S.residueEvalInv (S.residueEval s) ∈ Ch.requiredList)
    (hmu : c.IsMonomialTimesUnit S.extendedTower.numBlocks (addValReal (S.residueEval s)) (S.residueEval s)) :
    s / S.residueEvalInv (S.residueEval s) - 1 ∈ S.scaledParamIdealSet (S.chartScaledHenselization c (S.scaleExponent s0 M)) (S.scaleExponent s0 M) ∧
    ∃ v ∈ S.chartScaledHenselization c (S.scaleExponent s0 M), v ≠ 0 ∧ v⁻¹ ∈ S.chartScaledHenselization c (S.scaleExponent s0 M) ∧ s = v * S.liftedMonomial (addValReal (S.residueEval s)) := by
  have hc : c.IsTowerChart := hMB.1
  have hM := mv_mem_divisibleValueGroup_and_Lat hCM hMB
  have haK : S.residueEval s ∈ algClosureInCompletion S.residueField := hS.residueEval_mem s hs
  have hinv : (S.residueEvalInv (S.residueEval s))⁻¹ = S.residueEvalInv (S.residueEval s)⁻¹ := (LiftAlgebra.up_inv h1 hS haK).symm
  have hupi := up_mem_liftFieldAlgClosure_and_ev_up h1 ((algClosureInCompletion S.residueField).inv_mem haK)
  have hhR : s / S.residueEvalInv (S.residueEval s) ∈ S.chartScaledHenselization c (S.scaleExponent s0 M) := listed_mem_henselRing hS hOK hL4 h7 hCM hMB hl
  have hOsh := henselRing_le_Osh hS hL2 hD5 hc hM
  have hevh : S.residueEval (s / S.residueEvalInv (S.residueEval s)) = 1 := by
    rw [div_eq_mul_inv, hinv, hS.residueEval_mul _ hs _ hupi.1.1, hupi.2, mul_inv_cancel₀ hev]
  have hR1 : s / S.residueEvalInv (S.residueEval s) - 1 ∈ S.chartScaledHenselization c (S.scaleExponent s0 M) := Subalgebra.sub_mem _ hhR (Subalgebra.one_mem _)
  refine ⟨⟨⟨_, hR1⟩, rfl, mem_scaledParamIdeal_of_ev_eq_zero h1 hS hL2 hD5 h7 hc hM ⟨_, hR1⟩ ?_⟩, ?_⟩
  · show S.residueEval (s / S.residueEvalInv (S.residueEval s) - 1) = 0
    rw [LiftAlgebra.ev_sub hS (hOsh hhR) S.strictHenselization.one_mem, hevh, ev_one_of_isStandard hS, sub_self]
  · have hu := inverse_mem_henselRing_of_norm_ev_eq_one hS hL2 hD5 hc hM hhR (by rw [hevh, norm_one]; exact lt_irrefl 1)
    obtain ⟨-, γLat, hg, hg', -⟩ := hmu
    have hγQ : addValReal (S.residueEval s) ∈ divisibleValueGroup S.residueField := lat_subset_divisibleValueGroup hc _ γLat
    have hF := hS.frame_standard.2
    have hgK := mem_Ka_of_mem_towerRing_top hS h7 hc hg
    have hg'K := mem_Ka_of_mem_towerRing_top hS h7 hc hg'
    have hgR := up_mem_henselRing h1 hS h7 hc (S.scaleExponent s0 M) hg
    have hg'R := up_mem_henselRing h1 hS h7 hc (S.scaleExponent s0 M) hg'
    have e0 := hF.valuePow_add (-addValReal (S.residueEval s)) ((divisibleValueGroup S.residueField).neg_mem hγQ) (addValReal (S.residueEval s)) hγQ
    rw [neg_add_cancel, LiftAlgebra.xpow_zero hS] at e0
    have hprod : (S.frame.valuePow (-addValReal (S.residueEval s)) * S.residueEval s) * (S.frame.valuePow (addValReal (S.residueEval s)) * (S.residueEval s)⁻¹) = 1 := by
      calc (S.frame.valuePow (-addValReal (S.residueEval s)) * S.residueEval s) * (S.frame.valuePow (addValReal (S.residueEval s)) * (S.residueEval s)⁻¹)
          = (S.frame.valuePow (-addValReal (S.residueEval s)) * S.frame.valuePow (addValReal (S.residueEval s))) * (S.residueEval s * (S.residueEval s)⁻¹) := by ring
        _ = 1 := by rw [← e0, mul_inv_cancel₀ hev, one_mul]
    have hupprod : S.residueEvalInv (S.frame.valuePow (-addValReal (S.residueEval s)) * S.residueEval s) * S.residueEvalInv (S.frame.valuePow (addValReal (S.residueEval s)) * (S.residueEval s)⁻¹) = 1 := by
      rw [← LiftAlgebra.up_mul h1 hS hgK hg'K, hprod, LiftAlgebra.up_one h1 hS]
    have hupg0 : S.residueEvalInv (S.frame.valuePow (-addValReal (S.residueEval s)) * S.residueEval s) ≠ 0 := by
      intro e; rw [e, zero_mul] at hupprod; exact zero_ne_one hupprod
    have hupginv : (S.residueEvalInv (S.frame.valuePow (-addValReal (S.residueEval s)) * S.residueEval s))⁻¹ = S.residueEvalInv (S.frame.valuePow (addValReal (S.residueEval s)) * (S.residueEval s)⁻¹) :=
      (eq_inv_of_mul_eq_one_right hupprod).symm
    have haeq : S.residueEval s = S.frame.valuePow (addValReal (S.residueEval s)) * (S.frame.valuePow (-addValReal (S.residueEval s)) * S.residueEval s) := by
      rw [← mul_assoc, ← hF.valuePow_add _ hγQ _ ((divisibleValueGroup S.residueField).neg_mem hγQ), add_neg_cancel, LiftAlgebra.xpow_zero hS, one_mul]
    have hupa' : S.residueEvalInv (S.residueEval s) = S.liftedMonomial (addValReal (S.residueEval s)) * S.residueEvalInv (S.frame.valuePow (-addValReal (S.residueEval s)) * S.residueEval s) := by
      conv_lhs => rw [haeq]
      rw [LiftAlgebra.up_mul h1 hS (hF.valuePow_mem _ hγQ) hgK]; rfl
    have hupa0 : S.residueEvalInv (S.residueEval s) ≠ 0 := LiftAlgebra.up_ne_zero h1 hS haK hev
    refine ⟨s / S.residueEvalInv (S.residueEval s) * S.residueEvalInv (S.frame.valuePow (-addValReal (S.residueEval s)) * S.residueEval s), Subalgebra.mul_mem _ hhR hgR,
      mul_ne_zero hu.1 hupg0, ?_, ?_⟩
    · rw [mul_inv, hupginv]; exact Subalgebra.mul_mem _ hu.2 hg'R
    · calc s = s / S.residueEvalInv (S.residueEval s) * S.residueEvalInv (S.residueEval s) := by rw [div_mul_cancel₀ _ hupa0]
        _ = _ := by rw [hupa']; ring

theorem isUnitMulLaurentMonomial_of_eq_unit_mul_X (h1 : CoefficientFieldLifts S) (hS : S.IsStandard) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {R : Subalgebra k E}
    {s v : E} (hv : v ∈ R) (hv0 : v ≠ 0) (hvi : v⁻¹ ∈ R) {γ : ℝ} (hγ : γ ∈ c.lattice) (e : s = v * S.liftedMonomial γ) :
    IsUnitMulLaurentMonomial R (S.chartMonomialCoord c) s := by
  obtain ⟨b, hb⟩ := exists_X_eq_prod_chartMonomialCoord_zpow h1 hS c hc hγ
  exact ⟨v, hv, hv0, hvi, b, by rw [e, hb]⟩

theorem xpow_Mv_shift_mem_towerRingZero (hS : S.IsStandard) {Ch : ExpansionChoices S} {Cq : Ω → ℝ} {c : TowerChart S.frame S.extendedTower} {s0 M γT : ℝ}
    (hCM : S.IsScaleChoice Ch Cq c s0 M γT) (hMB : S.ChartMeetsRequirements Ch Cq c s0 M γT) (i : Fin S.dim) :
    S.frame.valuePow (S.scaleExponent s0 M i - M + S.dim * |s0|) ∈ c.stageRing 0 := by
  have hEp := hMB.2.2.2.2.2.2.2
  have hs0Q : s0 ∈ divisibleValueGroup S.residueField := hCM.1
  have hMQ : M ∈ divisibleValueGroup S.residueField := hCM.2.1
  have habsQ := abs_mem_divisibleValueGroup_of_mem (S := S) hs0Q
  have habs : S.frame.valuePow |s0| ∈ c.stageRing 0 := hEp _ abs_shift_mem_baseChartExponents
  have hxM : S.frame.valuePow M ∈ c.stageRing 0 := hEp _ exponentBound_mem_baseChartExponents
  unfold scaleExponent
  split_ifs with hi
  · have e : 2 * M - M + S.dim * |s0| = M + S.dim • |s0| := by rw [nsmul_eq_mul]; ring
    rw [e]; exact xpow_add_mem_towerRingZero hS hMQ (nsmul_mem habsQ _) hxM (xpow_nsmul_mem_towerRingZero hS habsQ habs _)
  · have hpos : S.blockPosition i ≤ S.dim := by
      by_cases hA : S.ExistsNonzeroParamResidue
      · rw [hS.blockPosition_eq_zero_of_existsNonzeroParamResidue hA i]; exact Nat.zero_le _
      · have h := (hS.blockPosition_lt_and_injective_in_block hA i (not_lt.1 hi)).1
        have hq : S.blockLength i ≤ S.dim := by
          unfold blockLength
          calc _ ≤ (Finset.univ : Finset (Fin S.dim)).card := Finset.card_filter_le _ _
            _ = S.dim := by rw [Finset.card_univ, Fintype.card_fin]
        omega
    by_cases h0 : 0 ≤ s0
    · have e : M + S.blockPosition i * s0 - M + S.dim * |s0| = (S.blockPosition i + S.dim) • |s0| := by
        rw [nsmul_eq_mul, abs_of_nonneg h0]; push_cast; ring
      rw [e]; exact xpow_nsmul_mem_towerRingZero hS habsQ habs _
    · have e : M + S.blockPosition i * s0 - M + S.dim * |s0| = (S.dim - S.blockPosition i) • |s0| := by
        rw [nsmul_eq_mul, abs_of_neg (not_le.1 h0), Nat.cast_sub hpos]; ring
      rw [e]; exact xpow_nsmul_mem_towerRingZero hS habsQ habs _

theorem idealGen_div_X_mem_henselRing (hS : S.IsStandard) {Ch : ExpansionChoices S} (hOK : Ch.IsValid) (h1 : CoefficientFieldLifts S) (hL2 : ValuationRingPreimageHenselian S)
    (hL4 : ScaledHenselizationPassesDown S) (hD5 : ChartScaledHenselizationIsRegular S) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {Cq : Ω → ℝ} {c : TowerChart S.frame S.extendedTower}
    {s0 M γT : ℝ} (hCM : S.IsScaleChoice Ch Cq c s0 M γT) (hMB : S.ChartMeetsRequirements Ch Cq c s0 M γT) (j : Fin Ch.numIdealGenerators) :
    Ch.idealGenerators j / S.liftedMonomial 1 ∈ S.chartScaledHenselization c (S.scaleExponent s0 M) := by
  have hc : c.IsTowerChart := hMB.1
  have hM := mv_mem_divisibleValueGroup_and_Lat hCM hMB
  have hEp := hMB.2.2.2.2.2.2.2
  have h1Q : (1 : ℝ) ∈ divisibleValueGroup S.residueField := lat_subset_divisibleValueGroup hc 1 hMB.2.2.2.2.2.2.1.2.2.2.2.2.2
  have hCQ : Ch.scaleConstant ∈ divisibleValueGroup S.residueField := hOK.scaleConstant_spec.1
  by_cases hj : S.residueEval (Ch.idealGenerators j) ≠ 0
  · have hβR : Ch.idealGenerators j ∈ S.chartScaledHenselization c (S.scaleExponent s0 M) := chartAlgebra_le_henselRing hS hOK hL4 h7 hCM hMB (hOK.idealGenerators_mem j)
    have hsl : Ch.idealGenerators j ∈ Ch.residueNormalizedElements := Or.inl (Or.inl (Or.inr ⟨j, rfl, hj⟩))
    have hl : Ch.idealGenerators j / S.residueEvalInv (S.residueEval (Ch.idealGenerators j)) ∈ Ch.requiredList := Or.inl (Or.inr ⟨_, hsl, rfl⟩)
    have hmu := hMB.2.2.1 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, hsl, rfl⟩))))) hj
    obtain ⟨-, v, hv, -, -, e⟩ :=
      exists_unit_mul_X_of_listed hS hOK h1 hL2 hL4 hD5 h7 hCM hMB (henselRing_le_Osh hS hL2 hD5 hc hM hβR) hj hl hmu
    have hγQ : addValReal (S.residueEval (Ch.idealGenerators j)) ∈ divisibleValueGroup S.residueField := lat_subset_divisibleValueGroup hc _ hmu.2.1
    have hxm : S.liftedMonomial (addValReal (S.residueEval (Ch.idealGenerators j)) - 1) ∈ S.chartScaledHenselization c (S.scaleExponent s0 M) :=
      x_mem_henselRing_of_xpow_mem h1 hS h7 hc _ (hEp _ (valuation_idealGen_sub_one_mem_baseChartExponents j hj))
    rw [e, mul_div_assoc, ← LiftAlgebra.X_sub h1 hS hγQ h1Q]
    exact Subalgebra.mul_mem _ hv hxm
  · push Not at hj
    obtain ⟨hsum, -⟩ := hOK.idealGeneratorCoeffs_spec j hj
    have heQ : (S.dim : ℝ) * |s0| ∈ divisibleValueGroup S.residueField := by
      rw [← nsmul_eq_mul]; exact nsmul_mem (abs_mem_divisibleValueGroup_of_mem hCM.1) _
    have hterm : ∀ i, S.regularParams i * Ch.idealGeneratorCoeffs j i / S.liftedMonomial 1 =
        S.scaledParam (S.scaleExponent s0 M) i * S.liftedMonomial (S.scaleExponent s0 M i - Ch.scaleConstant - 1) * (S.liftedMonomial Ch.scaleConstant * Ch.idealGeneratorCoeffs j i) := by
      intro i
      have hMi := (hM i).1
      have hXM : S.liftedMonomial (S.scaleExponent s0 M i) ≠ 0 := LiftAlgebra.X_ne_zero h1 hS hMi
      have e1 : S.liftedMonomial (S.scaleExponent s0 M i - Ch.scaleConstant - 1) * S.liftedMonomial Ch.scaleConstant = S.liftedMonomial (S.scaleExponent s0 M i) / S.liftedMonomial 1 := by
        rw [← LiftAlgebra.X_add h1 hS ((divisibleValueGroup S.residueField).sub_mem ((divisibleValueGroup S.residueField).sub_mem hMi hCQ) h1Q) hCQ,
          ← LiftAlgebra.X_sub h1 hS hMi h1Q]
        congr 1; ring
      have e2 : S.regularParams i = S.scaledParam (S.scaleExponent s0 M) i * S.liftedMonomial (S.scaleExponent s0 M i) := by
        unfold scaledParam; rw [div_mul_cancel₀ _ hXM]
      calc S.regularParams i * Ch.idealGeneratorCoeffs j i / S.liftedMonomial 1
          = S.scaledParam (S.scaleExponent s0 M) i * (S.liftedMonomial (S.scaleExponent s0 M i) / S.liftedMonomial 1) * Ch.idealGeneratorCoeffs j i := by rw [e2]; ring
        _ = _ := by rw [← e1]; ring
    rw [hsum, Finset.sum_div]
    refine Subalgebra.sum_mem _ (fun i _ => ?_)
    rw [hterm i]
    refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (omega_mem_henselRing c _ i) ?_) ?_
    · refine x_mem_henselRing_of_xpow_mem h1 hS h7 hc _ ?_
      have e : S.scaleExponent s0 M i - Ch.scaleConstant - 1 = (M - S.dim * |s0| - Ch.scaleConstant - 1) + (S.scaleExponent s0 M i - M + S.dim * |s0|) := by
        ring
      rw [e]
      refine xpow_add_mem_towerRingZero hS ?_ ?_ (hEp _ exponentBound_sub_mem_baseChartExponents) (xpow_Mv_shift_mem_towerRingZero hS hCM hMB i)
      · exact (divisibleValueGroup S.residueField).sub_mem ((divisibleValueGroup S.residueField).sub_mem ((divisibleValueGroup S.residueField).sub_mem hCM.2.1 heQ) hCQ) h1Q
      · exact (divisibleValueGroup S.residueField).add_mem ((divisibleValueGroup S.residueField).sub_mem (hM i).1 hCM.2.1) heQ
    · exact listed_mem_henselRing hS hOK hL4 h7 hCM hMB
        (Or.inr ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, i, hj, rfl⟩))))))), rfl⟩)

theorem x_one_mem_span_idealGen (hS : S.IsStandard) {Ch : ExpansionChoices S} (hOK : Ch.IsValid) (h1 : CoefficientFieldLifts S) (hL2 : ValuationRingPreimageHenselian S)
    (hL4 : ScaledHenselizationPassesDown S) (hD5 : ChartScaledHenselizationIsRegular S) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {Cq : Ω → ℝ} {c : TowerChart S.frame S.extendedTower}
    {s0 M γT : ℝ} (hCM : S.IsScaleChoice Ch Cq c s0 M γT) (hMB : S.ChartMeetsRequirements Ch Cq c s0 M γT) :
    ∃ a : Fin Ch.numIdealGenerators → E, (∀ j, a j ∈ S.chartScaledHenselization c (S.scaleExponent s0 M)) ∧ S.liftedMonomial 1 = ∑ j, a j * Ch.idealGenerators j := by
  classical
  have hc : c.IsTowerChart := hMB.1
  have hM := mv_mem_divisibleValueGroup_and_Lat hCM hMB
  obtain ⟨j0, hj0⟩ := hOK.idealGenerators_valuation.2
  have hne : S.residueEval (Ch.idealGenerators j0) ≠ 0 := by
    intro h; unfold residueValuation at hj0; rw [h, nu_zero'] at hj0; exact EReal.coe_ne_top 1 hj0.symm
  have hv1 : addValReal (S.residueEval (Ch.idealGenerators j0)) = 1 := by
    unfold residueValuation at hj0; rw [nu_of_ne hne] at hj0; exact_mod_cast hj0
  have hβR : Ch.idealGenerators j0 ∈ S.chartScaledHenselization c (S.scaleExponent s0 M) := chartAlgebra_le_henselRing hS hOK hL4 h7 hCM hMB (hOK.idealGenerators_mem j0)
  have hsl : Ch.idealGenerators j0 ∈ Ch.residueNormalizedElements := Or.inl (Or.inl (Or.inr ⟨j0, rfl, hne⟩))
  have hl : Ch.idealGenerators j0 / S.residueEvalInv (S.residueEval (Ch.idealGenerators j0)) ∈ Ch.requiredList := Or.inl (Or.inr ⟨_, hsl, rfl⟩)
  have hmu := hMB.2.2.1 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, hsl, rfl⟩))))) hne
  obtain ⟨-, v, -, hv0, hvi, e⟩ :=
    exists_unit_mul_X_of_listed hS hOK h1 hL2 hL4 hD5 h7 hCM hMB (henselRing_le_Osh hS hL2 hD5 hc hM hβR) hne hl hmu
  rw [hv1] at e
  refine ⟨fun j => if j = j0 then v⁻¹ else 0, fun j => ?_, ?_⟩
  · show (if j = j0 then v⁻¹ else 0) ∈ _
    split_ifs
    · exact hvi
    · exact Subalgebra.zero_mem _
  · simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [e, ← mul_assoc, inv_mul_cancel₀ hv0, one_mul]

theorem monomial_exponent_pos_of_dvd_pow (h1 : CoefficientFieldLifts S) (hS : S.IsStandard) (hD5 : ChartScaledHenselizationIsRegular S) (h7 : ChartRingsRegularHenselisation S.residueField S.frame)
    {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField ∧ M i ∈ c.lattice)
    (b : Fin S.frame.valueRank → ℤ) (a : Fin S.dim → ℕ) {v : E} (hv : v ∈ S.chartScaledHenselization c M) (hvi : v⁻¹ ∈ S.chartScaledHenselization c M) (hv0 : v ≠ 0)
    (Nf : ℕ) (i : Fin S.frame.valueRank) {t : E} (ht : t ∈ S.chartScaledHenselization c M)
    (heq : (v * (∏ l, S.chartMonomialCoord c l ^ b l) * ∏ l, S.scaledParam M l ^ a l) ^ Nf = S.chartMonomialCoord c i * t) : 0 < b i := by
  classical
  by_contra hbi
  push Not at hbi
  obtain ⟨hreg, hspan, hdim⟩ := (hD5 c hc M hM).2.2.1
  let y : Fin S.frame.valueRank ⊕ S.extendedTower.Index ⊕ Fin S.dim → S.chartScaledHenselization c M :=
    Sum.elim (fun l => ⟨S.chartMonomialCoord c l, chartMonomialCoord_mem_henselRing h1 hS h7 hc M l⟩)
      (Sum.elim (fun p => ⟨S.residueEvalInv (c.normalizedCoord p), up_mem_henselRing h1 hS h7 hc M (towerCoord_mem_towerRing_top c p)⟩)
        (fun l => ⟨S.scaledParam M l, omega_mem_henselRing c M l⟩))
  have hspan' : Ideal.span (Set.range y) = IsLocalRing.maximalIdeal (S.chartScaledHenselization c M) := by
    rw [← hspan]; congr 1; ext z; constructor
    · rintro ⟨(l | p | l), rfl⟩
      · exact Or.inl ⟨l, rfl⟩
      · exact Or.inr (Or.inl ⟨p, rfl⟩)
      · exact Or.inr (Or.inr ⟨l, rfl⟩)
    · rintro (⟨l, h⟩ | ⟨p, h⟩ | ⟨l, h⟩)
      · exact ⟨Sum.inl l, Subtype.ext h.symm⟩
      · exact ⟨Sum.inr (Sum.inl p), Subtype.ext h.symm⟩
      · exact ⟨Sum.inr (Sum.inr l), Subtype.ext h.symm⟩
  have hdim' : ringKrullDim (S.chartScaledHenselization c M) = (Fintype.card (Fin S.frame.valueRank ⊕ S.extendedTower.Index ⊕ Fin S.dim) : WithBot ℕ∞) := by
    rw [hdim, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.add_assoc]
  have hx0 : ∀ l, S.chartMonomialCoord c l ≠ 0 := fun l => LiftAlgebra.X_ne_zero h1 hS (hc.isBaseChart.exponent_mem l)
  let ex : Fin S.frame.valueRank ⊕ S.extendedTower.Index ⊕ Fin S.dim → ℕ :=
    Sum.elim (fun l => ((Nf : ℤ) * (b l + |b l|)).toNat) (Sum.elim (fun _ => 0) (fun l => Nf * a l))
  have hex : ex (Sum.inl i) = 0 := by
    show ((Nf : ℤ) * (b i + |b i|)).toNat = 0
    rw [abs_of_nonpos hbi]; simp
  have hvR : IsUnit (⟨v, hv⟩ : S.chartScaledHenselization c M) :=
    ⟨⟨⟨v, hv⟩, ⟨v⁻¹, hvi⟩, Subtype.ext (mul_inv_cancel₀ hv0), Subtype.ext (inv_mul_cancel₀ hv0)⟩, rfl⟩
  have hfac : ∀ l, (S.chartMonomialCoord c l ^ b l) ^ Nf * S.chartMonomialCoord c l ^ (Nf * (b l).natAbs) =
      S.chartMonomialCoord c l ^ ((Nf : ℤ) * (b l + |b l|)).toNat := by
    intro l
    have hnn : 0 ≤ (Nf : ℤ) * (b l + |b l|) :=
      mul_nonneg (by positivity) (by linarith [neg_abs_le (b l)])
    rw [← zpow_natCast (S.chartMonomialCoord c l ^ b l), ← zpow_mul, ← zpow_natCast (S.chartMonomialCoord c l) (Nf * _),
      ← zpow_add₀ (hx0 l), ← zpow_natCast (S.chartMonomialCoord c l) (Int.toNat _), Int.toNat_of_nonneg hnn]
    congr 1; push_cast; ring
  have hQ : (∏ l, S.chartMonomialCoord c l ^ b l) ^ Nf * ∏ l, S.chartMonomialCoord c l ^ (Nf * (b l).natAbs) =
      ∏ l, S.chartMonomialCoord c l ^ ((Nf : ℤ) * (b l + |b l|)).toNat := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun l _ => hfac l)
  have hΩ : (∏ l, S.scaledParam M l ^ a l) ^ Nf = ∏ l, S.scaledParam M l ^ (Nf * a l) := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl (fun l _ => by rw [← pow_mul, mul_comm])
  have hD : (v * (∏ l, S.chartMonomialCoord c l ^ b l) * ∏ l, S.scaledParam M l ^ a l) ^ Nf * ∏ l, S.chartMonomialCoord c l ^ (Nf * (b l).natAbs) =
      v ^ Nf * ((∏ l, S.chartMonomialCoord c l ^ ((Nf : ℤ) * (b l + |b l|)).toNat) * ∏ l, S.scaledParam M l ^ (Nf * a l)) := by
    rw [← hQ, ← hΩ, mul_pow, mul_pow]; ring
  refine regularParam_not_dvd_unit_mul_monomial y hspan' hdim' (Sum.inl i) ex hex _ (hvR.pow Nf)
    ⟨⟨t * ∏ l, S.chartMonomialCoord c l ^ (Nf * (b l).natAbs), Subalgebra.mul_mem _ ht
      (Subalgebra.prod_mem _ (fun l _ => Subalgebra.pow_mem _ (chartMonomialCoord_mem_henselRing h1 hS h7 hc M l) _))⟩, ?_⟩
  apply Subtype.ext
  rw [Subalgebra.coe_mul, Subalgebra.coe_pow, SubmonoidClass.coe_finsetProd, Fintype.prod_sum_type,
    Fintype.prod_sum_type, Subalgebra.coe_mul]
  simp only [y, ex, Sum.elim_inl, Sum.elim_inr, Subalgebra.coe_pow, pow_zero, Subalgebra.coe_one,
    Finset.prod_const_one, one_mul]
  rw [← hD, heq]
  ring

theorem chartRingContainsAffineRing_holds (S : StrictHenselianSetting k Ω E) (Ch : ExpansionChoices S) (hS : S.IsStandard) (hOK : Ch.IsValid) (h1 : CoefficientFieldLifts S)
    (hL2 : ValuationRingPreimageHenselian S) (hL4 : ScaledHenselizationPassesDown S) (hD5 : ChartScaledHenselizationIsRegular S) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) (h5 : BaseMonomialMembership S.residueField S.frame) :
    ChartRingContainsAffineRing S Ch := by
  intro Cq _hCq c s0 M γT hCM hMB
  have hc : c.IsTowerChart := hMB.1
  have hM := mv_mem_divisibleValueGroup_and_Lat hCM hMB
  have h1Q : (1 : ℝ) ∈ divisibleValueGroup S.residueField := lat_subset_divisibleValueGroup hc 1 hMB.2.2.2.2.2.2.1.2.2.2.2.2.2
  have hβ := fun j => idealGen_div_X_mem_henselRing hS hOK h1 hL2 hL4 hD5 h7 hCM hMB j
  refine ⟨chartAlgebra_le_henselRing hS hOK hL4 h7 hCM hMB, ?_, ⟨hβ, x_one_mem_span_idealGen hS hOK h1 hL2 hL4 hD5 h7 hCM hMB,
    fun i => xpow_one_sub_gam_mem_towerRingZero hS h5 hOK hMB i⟩, ?_⟩
  · intro s hs hev hl hmu
    obtain ⟨hom, v, hv, hv0, hvi, e⟩ := exists_unit_mul_X_of_listed hS hOK h1 hL2 hL4 hD5 h7 hCM hMB hs hev hl hmu
    exact ⟨hom, isUnitMulLaurentMonomial_of_eq_unit_mul_X h1 hS hc hv hv0 hvi hmu.2.1 e⟩
  · obtain ⟨-, -, hvO, hv0, hviO⟩ := hOK.boundaryEquation_eq_unit_mul
    have hvOsh := hS.kummerNormalization_le hvO
    have hviOsh := hS.kummerNormalization_le hviO
    have hev : S.residueEval Ch.boundaryUnit ≠ 0 := by
      intro h
      have := hS.residueEval_mul _ hvOsh _ hviOsh
      rw [mul_inv_cancel₀ hv0, ev_one_of_isStandard hS, h, zero_mul] at this
      exact one_ne_zero this
    have hsl : Ch.boundaryUnit ∈ Ch.residueNormalizedElements := Or.inl (Or.inl (Or.inl rfl))
    have hl : Ch.boundaryUnit / S.residueEvalInv (S.residueEval Ch.boundaryUnit) ∈ Ch.requiredList := Or.inl (Or.inr ⟨_, hsl, rfl⟩)
    have hmu := hMB.2.2.1 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, hsl, rfl⟩))))) hev
    obtain ⟨-, v1, hv1, hv10, hv1i, e1⟩ := exists_unit_mul_X_of_listed hS hOK h1 hL2 hL4 hD5 h7 hCM hMB hvOsh hev hl hmu
    have hP0 : (∏ i, S.regularParams i ^ Ch.boundaryExponent i) ≠ 0 := by
      intro h; apply hv0; unfold ExpansionChoices.boundaryUnit; rw [h, div_zero]
    have hfpi : Ch.boundaryEquation = Ch.boundaryUnit * ∏ i, S.regularParams i ^ Ch.boundaryExponent i := by
      unfold ExpansionChoices.boundaryUnit; rw [div_mul_cancel₀ _ hP0]
    have hn : ∀ i, S.regularParams i = S.scaledParam (S.scaleExponent s0 M) i * S.liftedMonomial (S.scaleExponent s0 M i) := fun i => by
      unfold scaledParam; rw [div_mul_cancel₀ _ (LiftAlgebra.X_ne_zero h1 hS (hM i).1)]
    have hprodn : ∏ i, S.regularParams i ^ Ch.boundaryExponent i =
        (∏ i, S.scaledParam (S.scaleExponent s0 M) i ^ Ch.boundaryExponent i) * S.liftedMonomial (∑ i, Ch.boundaryExponent i • S.scaleExponent s0 M i) := by
      rw [LiftAlgebra.X_sum h1 hS _ _ (fun i => nsmul_mem (hM i).1 _), ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [hn i, mul_pow, LiftAlgebra.X_nsmul h1 hS (hM i).1]
    have hNL : addValReal (S.residueEval Ch.boundaryUnit) + ∑ i, Ch.boundaryExponent i • S.scaleExponent s0 M i ∈ c.lattice :=
      c.lattice.add_mem hmu.2.1 (AddSubgroup.sum_mem _ (fun i _ => nsmul_mem (hM i).2 _))
    obtain ⟨b, hb⟩ := exists_X_eq_prod_chartMonomialCoord_zpow h1 hS c hc hNL
    have hfpi2 : Ch.boundaryEquation = v1 * (∏ i, S.chartMonomialCoord c i ^ b i) * ∏ i, S.scaledParam (S.scaleExponent s0 M) i ^ Ch.boundaryExponent i := by
      rw [hfpi, e1, hprodn, ← hb, LiftAlgebra.X_add h1 hS (lat_subset_divisibleValueGroup hc _ hmu.2.1)
        (Submodule.sum_mem _ (fun i _ => nsmul_mem (hM i).1 _))]
      ring
    refine ⟨v1, hv1, hv10, hv1i, b, fun i => ?_, hfpi2⟩
    obtain ⟨Nf, -, aa, haA, hsum⟩ := hOK.boundaryEquation_pow_mem_ideal
    have hX1 : S.liftedMonomial 1 ≠ 0 := LiftAlgebra.X_ne_zero h1 hS h1Q
    have hT : ∑ j, aa j * (Ch.idealGenerators j / S.liftedMonomial 1) ∈ S.chartScaledHenselization c (S.scaleExponent s0 M) :=
      Subalgebra.sum_mem _ (fun j _ => Subalgebra.mul_mem _ (chartAlgebra_le_henselRing hS hOK hL4 h7 hCM hMB (haA j)) (hβ j))
    have hfN : Ch.boundaryEquation ^ Nf = S.liftedMonomial 1 * ∑ j, aa j * (Ch.idealGenerators j / S.liftedMonomial 1) := by
      rw [hsum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      field_simp
    have hW : S.liftedMonomial (1 - c.exponent i) ∈ S.chartScaledHenselization c (S.scaleExponent s0 M) := x_mem_henselRing_of_xpow_mem h1 hS h7 hc _ (xpow_one_sub_gam_mem_towerRingZero hS h5 hOK hMB i)
    have hX1' : S.liftedMonomial 1 = S.chartMonomialCoord c i * S.liftedMonomial (1 - c.exponent i) := by
      unfold chartMonomialCoord
      rw [← LiftAlgebra.X_add h1 hS (hc.isBaseChart.exponent_mem i) ((divisibleValueGroup S.residueField).sub_mem h1Q (hc.isBaseChart.exponent_mem i))]
      congr 1; ring
    exact monomial_exponent_pos_of_dvd_pow h1 hS hD5 h7 hc hM b Ch.boundaryExponent hv1 hv1i hv10 Nf i (Subalgebra.mul_mem _ hW hT)
      (by rw [← hfpi2, hfN, hX1', mul_assoc])

end

end Foliation.Curves.LocalToGlobal
