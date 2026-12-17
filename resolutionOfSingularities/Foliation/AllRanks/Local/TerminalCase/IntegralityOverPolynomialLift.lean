import Foliation.AllRanks.Local.TerminalCase.PrincipalMaximalIdealCriterion
import Foliation.AllRanks.Local.TerminalCase.LocalizingElement
import Foliation.AllRanks.Local.TowerCharts.TowerChartLowerCoords
import Foliation.AllRanks.Local.TowerCharts.TowerChartMonPlusUnits
import Foliation.AllRanks.Local.TowerCharts.TowerLocContainsOsharp
import Foliation.AllRanks.Local.GradedData.HenselizationIndEtale
import Foliation.AllRanks.Local.Slicing.KummerStandardEtale
import Foliation.Curves.LocalToGlobal.RegularSystemOfParametersIndependent
import Foliation.Curves.LocalToGlobal.NormalLocalDomainHenselizationExists

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open IsLocalRing Curves.Local.Derivations Curves.LocalToGlobal StrictHenselianSetting GradedData RuleLists Statement TowerCharts TerminalCase Slicing

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {S : StrictHenselianSetting k Ω E} {L : TowerChartList S} {Cq : Ω → ℝ} {c : TowerChart S.frame S.extendedTower} {M : Fin S.dim → ℝ}

theorem isIntegrallyClosed_Ash (hS : S.IsStandardRings) : IsIntegrallyClosed (normalizationInParams S) := by
  refine isIntegrallyClosed_of_div_integral _ fun x a b ha hb hb0 he hx => mem_Ash.2 ⟨?_, ?_⟩
  · letI : Algebra S.affineRing (normalizationInParams S) := (Subalgebra.inclusion (A_le_Ash hS)).toRingHom.toAlgebra
    haveI : IsScalarTower S.affineRing (normalizationInParams S) E := IsScalarTower.of_algebraMap_eq fun _ => rfl
    haveI : Algebra.IsIntegral S.affineRing (normalizationInParams S) := ⟨fun z =>
      (isIntegral_algHom_iff (IsScalarTower.toAlgHom S.affineRing (normalizationInParams S) E) Subtype.val_injective).1 (mem_Ash.1 z.2).1⟩
    exact isIntegral_trans x hx
  · rw [(eq_div_iff hb0).2 he]
    exact (paramField S).div_mem (mem_Ash.1 ha).2 (mem_Ash.1 hb).2

theorem ash_le_R_of_meetsRules (hS : S.IsStandardRings) (hL : L.IsValid) (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) (hm : MeetsTowerChartRules S L Cq c M) :
    normalizationInParams S ≤ S.chartScaledHenselization c M := by
  have hP := hasSettingValuationFacts_of_toIsStandardRings hS
  have hAR := A_le_towerRing hS hP hL hM hm
  haveI : IsIntegrallyClosed (S.chartScaledHenselization c M) := CodimOne.CurvesInputs.R_isIntegrallyClosed hP.b2D5 hm.1 (mem_divisibleValueGroup_and_Lat_of_meetsTowerChartRules hm hM)
  intro z hz
  obtain ⟨h1, h2⟩ := mem_Ash.1 hz
  have hK : ∀ x : S.functionField, algebraMap S.functionField E x ∈ (fractionIntermediateField (S.chartScaledHenselization c M)).toSubfield := fun x => by
    obtain ⟨a, ha, b, hb, hb0, he⟩ := hS.affineRing_fraction x x.2
    exact ⟨a, hAR ha, b, hAR hb, hb0, he⟩
  have hle : paramField S ≤ (fractionIntermediateField (S.chartScaledHenselization c M)).toSubfield.toIntermediateField hK := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact ⟨S.regularParams i, n_mem_R_of_meetsTowerChartRules hS hP hM hm i, 1, one_mem _, one_ne_zero, by simp⟩
  obtain ⟨a, ha, b, hb, hb0, he⟩ := hle h2
  refine TowerCharts.mem_of_isIntegral_of_mul_eq (A := S.chartScaledHenselization c M) ⟨a, ha⟩ ⟨b, hb⟩ (fun h => hb0 (congrArg Subtype.val h))
    (by rw [he]; exact div_mul_cancel₀ _ hb0) ?_
  letI : Algebra S.affineRing (S.chartScaledHenselization c M) := (Subalgebra.inclusion hAR).toRingHom.toAlgebra
  haveI : IsScalarTower S.affineRing (S.chartScaledHenselization c M) E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact h1.tower_top

theorem monomial_X_mem_subalgebra (hS : S.IsStandardRings) (hc : c.IsTowerChart) (T : Subalgebra k E) (h1 : ∀ j, S.chartMonomialCoord c j ∈ T)
    (h2 : ∀ j, (S.chartMonomialCoord c j)⁻¹ ∈ T) {γ : ℝ} (hγ : γ ∈ c.lattice) : S.liftedMonomial γ ∈ T := by
  have hP := hasSettingValuationFacts_of_toIsStandardRings hS
  obtain ⟨n, hn⟩ := exists_eq_sum_zsmul_gam_of_mem_Lat c.toBaseChart hγ
  have e : S.liftedMonomial γ = ∏ j, S.chartMonomialCoord c j ^ n j := by
    have := up_prod_zpow hS hP.b2L1 Finset.univ (fun j => c.monomial j) n
      (fun j => CodimOne.CurvesInputs.chart_coord_mem_Ka_of_chartRingsRegularHenselisation_of_isStdRg hS hP.c1L7 hc (.inl j))
    rw [← xpow_sum_zsmul_gam hS.frame_standard.2 hc.isBaseChart, ← hn] at this
    exact this
  rw [e]
  refine T.prod_mem fun j _ => ?_
  rcases Int.eq_nat_or_neg (n j) with ⟨m, h | h⟩
  · rw [h, zpow_natCast]; exact T.pow_mem (h1 j) m
  · rw [h, zpow_neg, zpow_natCast, ← inv_pow]; exact T.pow_mem (h2 j) m

theorem monomial_X_inv_mem_subalgebra (hS : S.IsStandardRings) (hc : c.IsTowerChart) (T : Subalgebra k E) (h1 : ∀ j, S.chartMonomialCoord c j ∈ T)
    (h2 : ∀ j, (S.chartMonomialCoord c j)⁻¹ ∈ T) {γ : ℝ} (hγ : γ ∈ c.lattice) : (S.liftedMonomial γ)⁻¹ ∈ T := by
  rw [← X_neg_of_coefficientFieldLifts_of_isStdRg (hasSettingValuationFacts_of_toIsStandardRings hS).b2L1 hS (RuleLists.mem_divisibleValueGroup_of_mem_Lat hc hγ)]
  exact monomial_X_mem_subalgebra hS hc T h1 h2 (neg_mem hγ)

theorem chartMonomialCoord_pow_eq_prod_lx_pow (hS : S.IsStandardRings) (hc : c.IsTowerChart) {mp : ℕ} (hmp : ClearsExponentDenominators S c mp) (i : Fin S.frame.valueRank) :
    S.chartMonomialCoord c i ^ mp = ∏ j, S.monomialCoordLift j ^ scaledGamCoeff S c mp i j := by
  have hP := hasSettingValuationFacts_of_toIsStandardRings hS
  have hF := hS.frame_standard.2
  have hKa : c.monomial i ∈ algClosureInCompletion S.residueField := CodimOne.CurvesInputs.chart_coord_mem_Ka_of_chartRingsRegularHenselisation_of_isStdRg hS hP.c1L7 hc (.inl i)
  have hxK : ∀ j, S.frame.valueCoord j ∈ algClosureInCompletion S.residueField := fun j => Foliation.Curves.LocalToGlobal.StrictHenselianSetting.mem_algClosureInCompletion_of_mem_residueField (hF.valueCoord_mem j)
  have hΩ : c.monomial i ^ mp = ∏ j, S.frame.valueCoord j ^ scaledGamCoeff S c mp i j := by
    rw [show c.monomial i = S.frame.valuePow (c.exponent i) from rfl, ← xpow_nsmul hF (hc.isBaseChart.exponent_mem i) mp,
      show mp • c.exponent i = ((mp : ℤ) • c.exponent i) by rw [natCast_zsmul], scaledGamCoeff_spec hmp i,
      xpow_finset_sum hF _ _ (fun j _ => zsmul_mem (TowerCharts.addValReal_x_mem_divisibleValueGroup hS j) _)]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [xpow_zsmul hF (TowerCharts.addValReal_x_mem_divisibleValueGroup hS j), hF.valuePow_valueCoord j]
  have e1 : S.chartMonomialCoord c i = S.residueEvalInv (c.monomial i) := rfl
  rw [e1, ← up_pow_of_coefficientFieldLifts_of_isStdRg hP.b2L1 hS hKa, hΩ, up_prod_zpow hS hP.b2L1 _ _ _ hxK]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [show S.frame.valueCoord j = S.residueCoord (.inl j) from rfl, Foliation.Curves.LocalToGlobal.StrictHenselianSetting.residueEvalInv_residueCoord_of_isStandardRings hS hP.b2L1]
  rfl

theorem residueCoordLift_mem_liftedPolynomialRing (p : S.CoordIndex) : S.residueCoordLift p ∈ liftedPolynomialRing S := by
  rcases p with i | j | q
  · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩))))
  · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))
  · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨q, rfl⟩))

theorem lx_inv_mem_liftedPolynomialRing (i : Fin S.frame.valueRank) : (S.monomialCoordLift i)⁻¹ ∈ liftedPolynomialRing S :=
  Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))))

theorem n_mem_liftedPolynomialRing (i : Fin S.dim) : S.regularParams i ∈ liftedPolynomialRing S := Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)

theorem chartVariables_isIntegral (hS : S.IsStandardRings) (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) (hm : MeetsTowerChartRules S L Cq c M)
    (hDn : DnIsLeadCoeff S L c) {mp : ℕ} (hmp : ClearsExponentDenominators S c mp) (B W : Subalgebra k E) (hPB : liftedPolynomialRing S ≤ B)
    (hRW : S.chartScaledHenselization c M ≤ W) (hxW : ∀ j, (S.chartMonomialCoord c j)⁻¹ ∈ W) (hinv : ∀ z ∈ B, z⁻¹ ∈ W → z⁻¹ ∈ B)
    (a : MvPolynomial (CodimOne.CurvesInputs.ChartVariableIndex S) (CodimOne.CurvesInputs.liftedRationalFunctionField S)) : IsIntegral B (CodimOne.CurvesInputs.chartVariablesAeval S c M a) := by
  have hP := hasSettingValuationFacts_of_toIsStandardRings hS
  have hc : c.IsTowerChart := hm.1
  have hF := hS.frame_standard.2
  let T : Subalgebra k E := (integralClosure B E).restrictScalars k
  have hBT : ∀ z ∈ B, z ∈ T := fun z hz => isIntegral_algebraMap (x := (⟨z, hz⟩ : B))
  have hzp : ∀ (j : Fin S.frame.valueRank) (q : ℤ), S.monomialCoordLift j ^ q ∈ B := by
    intro j q
    rcases Int.eq_nat_or_neg q with ⟨m, h | h⟩
    · rw [h, zpow_natCast]; exact B.pow_mem (hPB (residueCoordLift_mem_liftedPolynomialRing (.inl j))) m
    · rw [h, zpow_neg, zpow_natCast, ← inv_pow]; exact B.pow_mem (hPB (lx_inv_mem_liftedPolynomialRing j)) m
  have hx1 : ∀ i, S.chartMonomialCoord c i ∈ T := fun i => by
    refine IsIntegral.of_pow hmp.1 (hBT _ ?_)
    rw [chartMonomialCoord_pow_eq_prod_lx_pow hS hc hmp]; exact B.prod_mem fun j _ => hzp j _
  have hx2 : ∀ i, (S.chartMonomialCoord c i)⁻¹ ∈ T := fun i => by
    refine IsIntegral.of_pow hmp.1 (hBT _ ?_)
    rw [inv_pow, chartMonomialCoord_pow_eq_prod_lx_pow hS hc hmp, ← Finset.prod_inv_distrib]
    exact B.prod_mem fun j _ => by rw [← zpow_neg]; exact hzp j _
  have hxW1 : ∀ j, S.chartMonomialCoord c j ∈ W := fun j => hRW (chartMonomialCoord_mem_towerRing hS hP.c1L7 hc j)
  have hFt : ∀ z ∈ CodimOne.CurvesInputs.liftedRationalFunctionField S, z ∈ B := by
    intro z hz
    have hadj : Algebra.adjoin k (Set.range (CodimOne.CurvesInputs.transcendentalCoordLifts S)) ≤ B := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨j, rfl⟩
      have : CodimOne.CurvesInputs.transcendentalCoordLifts S j = S.residueCoordLift (.inr (.inl j)) := Foliation.Curves.LocalToGlobal.StrictHenselianSetting.residueEvalInv_residueCoord_of_isStandardRings hS hP.b2L1 (.inr (.inl j))
      rw [this]; exact hPB (residueCoordLift_mem_liftedPolynomialRing _)
    obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hz
    have hsF : s⁻¹ ∈ CodimOne.CurvesInputs.liftedRationalFunctionField S := inv_mem (IntermediateField.algebra_adjoin_le_adjoin _ _ hs)
    rw [div_eq_mul_inv]
    exact B.mul_mem (hadj hr) (hinv s (hadj hs)
      (hRW (CodimOne.CurvesInputs.chartPolynomialLocalization_le_R hS hP.c1L7 hc hM (CodimOne.CurvesInputs.mem_chartPolynomialLocalization_of_mem_liftedRationalFunctionField_of_isStdRg hS hP.c1L7 hc hM hsF))))
  have ha : ∀ q : S.extendedTower.Index, S.residueEvalInv (c.center q) ∈ T := by
    intro q
    obtain ⟨Q, -, hQa, hlc⟩ := hDn q
    have hs := lowerTowerSet_subset_Ka hS hP.b2L1 q
    have hup : Algebra.adjoin k (S.residueEvalInv '' lowerTowerSet S q) ≤ B := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨i, -, rfl⟩ := (mem_lowerTowerSet_iff q).1 hw
      rw [Foliation.Curves.LocalToGlobal.StrictHenselianSetting.residueEvalInv_residueCoord_of_isStandardRings hS hP.b2L1]; exact hPB (residueCoordLift_mem_liftedPolynomialRing _)
    let Ψ : Algebra.adjoin k (lowerTowerSet S q) →+* B :=
      (Subalgebra.inclusion hup).toRingHom.comp (adjoinEquiv_up hS hP.b2L1 hs).toRingHom
    have haK : c.center q ∈ algClosureInCompletion S.residueField := Foliation.Curves.LocalToGlobal.StrictHenselianSetting.center_mem_algClosureInCompletion_of_isTowerChart_of_isStandardRings hS hP.b2L1 hc q
    have hev : Polynomial.aeval (S.residueEvalInv (c.center q)) (Q.map Ψ) = 0 := by
      rw [aeval_map_up hS hP.b2L1 hs Ψ (fun _ => rfl) Q haK, hQa, CodimOne.CurvesInputs.up_zero_of_isStdRg hS]
    obtain ⟨h0, hγ, -, hm2, -⟩ := (hm.2.2.2.2.1 q).1
    set d := L.towerDenominator q (c.center q) with hd
    have hdK : d ∈ algClosureInCompletion S.residueField := hlc ▸ (up_mem_adjoin_image hS hP.b2L1 hs _ Q.leadingCoeff.2).1
    have hΨ : ((Ψ Q.leadingCoeff : B) : E) = S.residueEvalInv d := by rw [← hlc]; rfl
    have hγG := RuleLists.mem_divisibleValueGroup_of_mem_Lat hc hγ
    have hj : q.1.val ≤ S.extendedTower.numBlocks := q.1.isLt.le
    have hwi : S.liftedMonomial (addValReal d) * (S.residueEvalInv d)⁻¹ ∈ S.chartScaledHenselization c M := by
      have := CodimOne.CurvesInputs.up_mem_R_of_mem_chartRing_of_coefficientFieldLifts_of_isStdRg hS hP.c1L7 hc hP.b2L1 hj hm2 M
      rwa [up_mul_of_toIsStandardRings hS hP.b2L1 (hF.valuePow_mem _ hγG) (inv_mem hdK), CodimOne.CurvesInputs.up_inv_of_isStdRg hS hdK] at this
    have hdW : (S.residueEvalInv d)⁻¹ ∈ W := by
      have e : (S.residueEvalInv d)⁻¹ = (S.liftedMonomial (addValReal d))⁻¹ * (S.liftedMonomial (addValReal d) * (S.residueEvalInv d)⁻¹) := by
        rw [← mul_assoc, inv_mul_cancel₀ (RuleLists.X_ne_zero_of_mem_divisibleValueGroup hS hP.b2L1 hγG), one_mul]
      rw [e]; exact W.mul_mem (monomial_X_inv_mem_subalgebra hS hc W hxW1 hxW hγ) (hRW hwi)
    have hd0 : S.residueEvalInv d ≠ 0 := by
      intro h
      have := CodimOne.CurvesInputs.ev_up_of_isStdRg hS hdK
      rw [h] at this
      exact h0 (this.symm.trans (by simpa using hS.residueEval_algebraMap (0 : k)))
    have hlc0 : Ψ Q.leadingCoeff ≠ 0 := fun h => hd0 (hΨ ▸ congrArg Subtype.val h)
    have hi := isIntegral_leadingCoeff_smul (Q.map Ψ) (S.residueEvalInv (c.center q)) hev
    rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero Ψ hlc0, Subalgebra.smul_def, smul_eq_mul, hΨ] at hi
    have e : S.residueEvalInv (c.center q) = (S.residueEvalInv d)⁻¹ * (S.residueEvalInv d * S.residueEvalInv (c.center q)) := by
      rw [← mul_assoc, inv_mul_cancel₀ hd0, one_mul]
    rw [e]
    exact T.mul_mem (hBT _ (hinv _ (hΨ ▸ (Ψ Q.leadingCoeff).2) hdW)) hi
  have hy : ∀ v, CodimOne.CurvesInputs.chartVariables S c M v ∈ T := by
    rintro (i | q | i)
    · exact hx1 i
    · have hρ := hc.radius_mem_lattice q
      have e : S.residueEvalInv (c.normalizedCoord q) = (S.towerCoordLift q - S.residueEvalInv (c.center q)) * (S.liftedMonomial (c.radius q))⁻¹ := by
        rw [← up_u_mul_X_eq_ly_sub_up_a hS hP hc q, mul_inv_cancel_right₀ (RuleLists.X_ne_zero_of_mem_divisibleValueGroup hS hP.b2L1 (RuleLists.mem_divisibleValueGroup_of_mem_Lat hc hρ))]
      show S.residueEvalInv (c.normalizedCoord q) ∈ T
      rw [e]
      exact T.mul_mem (T.sub_mem (hBT _ (hPB (residueCoordLift_mem_liftedPolynomialRing (.inr (.inr q))))) (ha q)) (monomial_X_inv_mem_subalgebra hS hc T hx1 hx2 hρ)
    · show S.regularParams i / S.liftedMonomial (M i) ∈ T
      rw [div_eq_mul_inv]
      exact T.mul_mem (hBT _ (hPB (n_mem_liftedPolynomialRing i))) (monomial_X_inv_mem_subalgebra hS hc T hx1 hx2 (mem_divisibleValueGroup_and_Lat_of_meetsTowerChartRules hm hM i).2)
  show CodimOne.CurvesInputs.chartVariablesAeval S c M a ∈ T
  induction a using MvPolynomial.induction_on with
  | C r => rw [CodimOne.CurvesInputs.chartVariablesAeval, MvPolynomial.aeval_C]; exact hBT _ (hFt _ r.2)
  | add p q hp hq => rw [map_add]; exact T.add_mem hp hq
  | mul_X p v hp => rw [map_mul, CodimOne.CurvesInputs.chartVariablesAeval, MvPolynomial.aeval_X]; exact T.mul_mem hp (hy v)

end Foliation.AllRanks.Local.TerminalCase
