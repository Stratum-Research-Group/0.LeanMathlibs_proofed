import Foliation.Curves.LocalToGlobal.GoodnessResidueDerivationNonzero

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.ThickTowers Local.BoundedCase LocalToGlobal

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

variable {S : StrictHenselianSetting k Ω E}

theorem X_sum (hS : S.IsStandard) (h1 : CoefficientFieldLifts S) {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, f i ∈ divisibleValueGroup S.residueField) : S.liftedMonomial (∑ i ∈ s, f i) = ∏ i ∈ s, S.liftedMonomial (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using X_zero hS h1
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha,
      X_add hS h1 (hf a (Finset.mem_insert_self a s)) ((divisibleValueGroup S.residueField).sum_mem fun i hi =>
        hf i (Finset.mem_insert_of_mem hi)), ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

namespace GoodnessData

variable {Ch : ExpansionChoices S} {Cq : Ω → ℝ} {c : TowerChart S.frame S.extendedTower} {s0 M γT : ℝ}
variable (H : GoodnessData S Ch Cq c s0 M γT)
include H

theorem gam_mem_divisibleValueGroup_and_Lat : S.goodnessExponent s0 M ∈ divisibleValueGroup S.residueField ∧ S.goodnessExponent s0 M ∈ c.lattice := by
  by_cases hA : S.ExistsNonzeroParamResidue
  · obtain ⟨l0, hl0, hE0, heA, -⟩ := minParamResidueValuation_attained hA
    have heR : S.minParamResidueValuation.toReal = addValReal (S.derivParamResidue l0) := by rw [heA, nu_eq_coe_addValReal hE0]; rfl
    have hgam : S.goodnessExponent s0 M = S.minParamResidueValuation.toReal - M := by unfold StrictHenselianSetting.goodnessExponent; rw [if_pos hA]
    have hmon := H.monoUnit_of_mem_monomialUnitList (Or.inr (Or.inl ⟨l0, hl0, rfl⟩)) hE0
    rw [hgam, heR]
    exact ⟨(divisibleValueGroup S.residueField).sub_mem (addValReal_mem_divisibleValueGroup' (El_mem_residueField H.isStd l0) hE0) H.M_mem_divisibleValueGroup, c.lattice.sub_mem hmon.2.1 H.M_mem_Lat⟩
  · rw [H.gam_eq_s0_of_noNonzeroParamResidue hA]; exact ⟨H.s0_mem_divisibleValueGroup, H.s0_mem_Lat⟩

theorem isGoodChartLogDerivation_X_neg_gam_smul_normalizedDerivation (hout : S.ParamResiduesZeroAndResidueDerivationNeZero → S.HasGoodResidueDerivation c γT) :
    S.IsGoodChartLogDerivation c (S.scaleExponent s0 M) (S.liftedMonomial (-(S.goodnessExponent s0 M)) • S.normalizedDerivation) := by
  by_cases hA : S.ExistsNonzeroParamResidue
  · exact H.isGoodChartLogDerivation_X_neg_gam_smul_normalizedDerivation_of_existsNonzeroParamResidue hA
  · by_cases h0 : S.residueDerivation = 0
    · exact H.isGoodChartLogDerivation_X_neg_gam_smul_normalizedDerivation_of_paramResiduesZeroAndResidueDerivationZero ⟨hA, h0⟩
    · exact H.isGoodChartLogDerivation_X_neg_gam_smul_normalizedDerivation_of_paramResiduesZeroAndResidueDerivationNeZero ⟨hA, h0⟩ (hout ⟨hA, h0⟩)

theorem inv_normalizingMonomial_mul_X_smul_Dc_eq : (S.normalizingMonomial * S.liftedMonomial (S.goodnessExponent s0 M))⁻¹ • S.foliationDerivation = S.liftedMonomial (-(S.goodnessExponent s0 M)) • S.normalizedDerivation := by
  unfold StrictHenselianSetting.normalizedDerivation StrictHenselianSetting.normalizingMonomial
  rw [smul_smul, mul_inv, X_neg H.isStd H.b2L1 H.gam_mem_divisibleValueGroup_and_Lat.1, ← Finset.prod_inv_distrib, mul_comm]
  congr 2
  exact Finset.prod_congr rfl fun i _ => by rw [zpow_neg]

theorem exists_normalizingMonomial_mul_X_eq_chartMonomialCoord_omega_monomial : ∃ (b : Fin S.frame.valueRank → ℤ) (cc : Fin S.dim → ℤ), (∀ i : Fin S.dim, S.numRoots ≤ (i : ℕ) → cc i = 0) ∧
    S.normalizingMonomial * S.liftedMonomial (S.goodnessExponent s0 M) = (∏ i, S.chartMonomialCoord c i ^ b i) * ∏ i, S.scaledParam (S.scaleExponent s0 M) i ^ cc i := by
  have hn : ∀ i, S.regularParams i = S.scaledParam (S.scaleExponent s0 M) i * S.liftedMonomial (S.scaleExponent s0 M i) := fun i => by
    unfold StrictHenselianSetting.scaledParam; rw [div_mul_cancel₀ _ (X_ne_zero H.isStd H.b2L1 (H.forall_Mv_mem_divisibleValueGroup i))]
  have hNG : ∀ i, ((S.divisorExponent i : ℤ) : ℝ) * S.scaleExponent s0 M i ∈ divisibleValueGroup S.residueField := fun i => intCast_mul_mem_divisibleValueGroup (H.forall_Mv_mem_divisibleValueGroup i) _
  have hg0 : S.normalizingMonomial = (∏ i, S.scaledParam (S.scaleExponent s0 M) i ^ S.divisorExponent i) * S.liftedMonomial (∑ i, ((S.divisorExponent i : ℤ) : ℝ) * S.scaleExponent s0 M i) := by
    unfold StrictHenselianSetting.normalizingMonomial
    rw [X_sum H.isStd H.b2L1 _ _ fun i _ => hNG i, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hn i, mul_zpow, ← zsmul_eq_mul, X_zsmul H.isStd H.b2L1 (H.forall_Mv_mem_divisibleValueGroup i)]
  have hNL : (∑ i, ((S.divisorExponent i : ℤ) : ℝ) * S.scaleExponent s0 M i) + S.goodnessExponent s0 M ∈ c.lattice :=
    c.lattice.add_mem (c.lattice.sum_mem fun i _ => intCast_mul_mem_addSubgroup (H.Mv_mem_divisibleValueGroup_and_Lat i).2 _) H.gam_mem_divisibleValueGroup_and_Lat.2
  obtain ⟨b, hb⟩ := exists_X_eq_chartMonomialCoord_monomial_of_mem_Lat H.isStd H.c1L7 H.isChart H.b2L1 hNL
  refine ⟨b, S.divisorExponent, fun i hi => H.isStd.divisorExponent_eq_zero i hi, ?_⟩
  rw [hg0, mul_assoc, ← X_add H.isStd H.b2L1 ((divisibleValueGroup S.residueField).sum_mem fun i _ => hNG i) H.gam_mem_divisibleValueGroup_and_Lat.1, hb, mul_comm]

end GoodnessData

theorem scaledDerivationIsGood (hS : S.IsStandard) {Ch : ExpansionChoices S} (hok : Ch.IsValid) (h1 : CoefficientFieldLifts S) (h2 : ValuationRingPreimageHenselian S) (h4 : ScaledHenselizationPassesDown S)
    (l5 : TowerDerivationsBoundedOnCharts S) (d5 : ChartScaledHenselizationIsRegular S) (d6 : ResidueDerivationExtension S Ch) (p1 : PrincipalPartApproximation S Ch) (der : DualDerivationsExist S)
    (L5 : BlockRingHenselisationOverHenselianBase S.residueField S.frame) (L7 : ChartRingsRegularHenselisation S.residueField S.frame) (L12 : ChartGoodPerturbationInvariance S.residueField S.frame) (D5 : BaseMonomialMembership S.residueField S.frame) :
    ScaledDerivationIsGood S Ch := by
  intro Cq hCq c s0 M γT hcm hmb hout
  have H : GoodnessData S Ch Cq c s0 M γT :=
    ⟨hS, hok, h1, h2, h4, l5, d5, d6, p1, der, L5, L7, L12, D5, hCq, hcm, hmb⟩
  refine ⟨H.gam_mem_divisibleValueGroup_and_Lat.1, H.gam_mem_divisibleValueGroup_and_Lat.2, H.isGoodChartLogDerivation_X_neg_gam_smul_normalizedDerivation hout, ?_, H.exists_normalizingMonomial_mul_X_eq_chartMonomialCoord_omega_monomial⟩
  rw [H.inv_normalizingMonomial_mul_X_smul_Dc_eq]; exact H.isGoodChartLogDerivation_X_neg_gam_smul_normalizedDerivation hout

end Foliation.Curves.LocalToGlobal
