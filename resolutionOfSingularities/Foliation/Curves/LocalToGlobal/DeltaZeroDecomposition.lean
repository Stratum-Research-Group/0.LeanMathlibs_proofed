import Foliation.Curves.LocalToGlobal.LinearPartGood

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.ThickTowers Local.BoundedCase LocalToGlobal

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

variable {S : StrictHenselianSetting k Ω E}

theorem rescalingCorrectionPart_mul (s0 M : ℝ) (a b : E) :
    rescalingCorrectionPart S s0 M (a * b) = a • rescalingCorrectionPart S s0 M b := by
  unfold rescalingCorrectionPart
  simp only [smul_add, Finset.smul_sum, smul_ite, smul_zero, smul_smul]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by split_ifs <;> [rw [mul_assoc]; rfl]
  · exact Finset.sum_congr rfl fun l _ => by
      split_ifs
      · congr 1; ring
      · rfl

namespace GoodnessData

variable {Ch : ExpansionChoices S} {Cq : Ω → ℝ} {c : TowerChart S.frame S.extendedTower} {s0 M γT : ℝ}
variable (H : GoodnessData S Ch Cq c s0 M γT)
include H

theorem normalizedDerivation_eq_normalizedDerivationPrincipalPart_add_X_smul_chartLogDerivations : ∃ W0 ∈ S.chartLogDerivations c (S.scaleExponent s0 M),
    S.normalizedDerivation = S.normalizedDerivationPrincipalPart Ch s0 M + S.liftedMonomial (M - S.errorExponent Ch.scaleConstant (S.centreBound Cq c.dataPairs) s0) • W0 := by
  obtain ⟨W0, hW0, he⟩ := H.b2P1 Cq H.cqOK c s0 M H.s0_mem_divisibleValueGroup H.M_mem_divisibleValueGroup H.choiceM.2.2.1 H.choiceM.2.2.2.2.2.2.1 H.isChart H.meetsB.2.1
    H.meetsB.2.2.2.1 ⟨H.constants_mem_Lat.1, H.constants_mem_Lat.2.1, H.constants_mem_Lat.2.2.1, H.constants_mem_Lat.2.2.2.1, H.constants_mem_Lat.2.2.2.2.1⟩
    (fun N hN => H.xpow_mem_R_zero_of_mem_baseChartExponents (by unfold StrictHenselianSetting.baseChartExponents; unfold StrictHenselianSetting.principalPartChartExponents at hN; exact Or.inl (Or.inl (Or.inl hN))))
  exact ⟨W0, hW0, by rw [← he]; abel⟩

theorem chartBoundary_subset_R : S.chartBoundary c (S.scaleExponent s0 M) ⊆ S.chartScaledHenselization c (S.scaleExponent s0 M) := by
  rintro x (⟨i, rfl⟩ | ⟨i, -, rfl⟩)
  · exact chartMonomialCoord_mem_R H.isStd H.c1L7 H.isChart H.b2L1 i _
  · exact H.omega_mem_R i

theorem omegaLinearPart_mem_chartLogDerivations (t : E) (ha : ∀ i : Fin S.dim, (i : ℕ) < S.numRoots → t * S.residueEvalInv (S.derivParamLogResidue i) ∈ S.chartScaledHenselization c (S.scaleExponent s0 M))
    (hb : ∀ l l' : Fin S.dim, S.numRoots ≤ (l : ℕ) → S.numRoots ≤ (l' : ℕ) →
      t * S.liftedMonomial (S.scaleExponent s0 M l' - S.scaleExponent s0 M l) * Ch.derivParamExpansionBlock l l' ∈ S.chartScaledHenselization c (S.scaleExponent s0 M)) :
    omegaLinearPart S Ch s0 M t ∈ S.chartLogDerivations c (S.scaleExponent s0 M) := by
  unfold omegaLinearPart
  refine add_mem_logDerivations' (sum_mem_logDerivations' _ _ fun i _ => ?_) (sum_mem_logDerivations' _ _ fun l _ => ?_)
  · split_ifs with hi
    · exact smul_mem_logDerivations' (H.omegaEulerDerivation_mem_chartLogDerivations hi) (ha i hi)
    · exact zero_mem_logDerivations' _
  · split_ifs with hl
    · refine smul_mem_logDerivations' (H.scaledParamDerivation_mem_chartLogDerivations hl) ((S.chartScaledHenselization c _).sum_mem fun l' _ => ?_)
      split_ifs with hl'
      · exact (S.chartScaledHenselization c _).mul_mem (hb l l' hl hl') (H.omega_mem_R l')
      · exact (S.chartScaledHenselization c _).zero_mem
    · exact zero_mem_logDerivations' _

theorem omegaConstantPart_mem_chartLogDerivations (t : E)
    (h : ∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → t * S.liftedMonomial (-(S.scaleExponent s0 M l)) * S.residueEvalInv (S.derivParamResidue l) ∈ S.chartScaledHenselization c (S.scaleExponent s0 M)) :
    omegaConstantPart S s0 M t ∈ S.chartLogDerivations c (S.scaleExponent s0 M) := by
  unfold omegaConstantPart
  refine sum_mem_logDerivations' _ _ fun l _ => ?_
  split_ifs with hl
  · exact smul_mem_logDerivations' (H.scaledParamDerivation_mem_chartLogDerivations hl) (h l hl)
  · exact zero_mem_logDerivations' _

theorem rescalingCorrectionPart_mem_chartLogDerivations (t : E) (h : ∀ i : Fin S.dim, t * S.residueEvalInv (S.monomialLogDerivative (S.scaleExponent s0 M i)) ∈ S.chartScaledHenselization c (S.scaleExponent s0 M)) :
    rescalingCorrectionPart S s0 M t ∈ S.chartLogDerivations c (S.scaleExponent s0 M) := by
  unfold rescalingCorrectionPart
  refine add_mem_logDerivations' (sum_mem_logDerivations' _ _ fun i _ => ?_) (sum_mem_logDerivations' _ _ fun l _ => ?_)
  · split_ifs with hi
    · exact smul_mem_logDerivations' (H.omegaEulerDerivation_mem_chartLogDerivations hi) (h i)
    · exact zero_mem_logDerivations' _
  · split_ifs with hl
    · exact smul_mem_logDerivations' (H.scaledParamDerivation_mem_chartLogDerivations hl) ((S.chartScaledHenselization c _).mul_mem (h l) (H.omega_mem_R l))
    · exact zero_mem_logDerivations' _

theorem rescalingCorrectionPart_apply_of_mem_liftFieldAlgClosure (t : E) {h : E} (hh : h ∈ S.liftFieldAlgClosure) : rescalingCorrectionPart S s0 M t h = 0 := by
  unfold rescalingCorrectionPart
  rw [Derivation.add_apply, derivation_finsetSum_apply, derivation_finsetSum_apply]
  rw [Finset.sum_eq_zero fun i _ => ?_, Finset.sum_eq_zero fun l _ => ?_, add_zero]
  · split_ifs
    · rw [Derivation.smul_apply, H.scaledParamDerivation_apply_of_mem_liftFieldAlgClosure l hh, smul_zero]
    · rfl
  · split_ifs
    · rw [Derivation.smul_apply, H.omegaEulerDerivation_apply_of_mem_liftFieldAlgClosure i hh, smul_zero]
    · rfl

theorem omegaLinearPart_omegaConstantPart_apply_omega (t : E) {j : Fin S.dim} (hj : S.numRoots ≤ (j : ℕ)) :
    omegaLinearPart S Ch s0 M t (S.scaledParam (S.scaleExponent s0 M) j) = (∑ l' : Fin S.dim, if S.numRoots ≤ (l' : ℕ) then
                     t * S.liftedMonomial (S.scaleExponent s0 M l' - S.scaleExponent s0 M j) * Ch.derivParamExpansionBlock j l' * S.scaledParam (S.scaleExponent s0 M) l' else 0) ∧
    omegaConstantPart S s0 M t (S.scaledParam (S.scaleExponent s0 M) j) = t * S.liftedMonomial (-(S.scaleExponent s0 M j)) * S.residueEvalInv (S.derivParamResidue j) ∧
    rescalingCorrectionPart S s0 M t (S.scaledParam (S.scaleExponent s0 M) j) = t * S.residueEvalInv (S.monomialLogDerivative (S.scaleExponent s0 M j)) * S.scaledParam (S.scaleExponent s0 M) j := by
  classical
  have hdI : ∀ i : Fin S.dim, (i : ℕ) < S.numRoots → omegaEulerDerivation S s0 M i (S.scaledParam (S.scaleExponent s0 M) j) = 0 := fun i hi => by
    rw [H.omegaEulerDerivation_apply_omega, if_neg (by rintro rfl; omega)]
  have hdO : ∀ l, S.scaledParamDerivation (S.scaleExponent s0 M) l (S.scaledParam (S.scaleExponent s0 M) j) = if l = j then 1 else 0 := fun l =>
    (H.scaledParamDerivation_Mv_spec l).2 j
  refine ⟨?_, ?_, ?_⟩
  · unfold omegaLinearPart
    rw [Derivation.add_apply, derivation_finsetSum_apply, derivation_finsetSum_apply, Finset.sum_eq_zero, zero_add,
      Finset.sum_eq_single j]
    · rw [if_pos hj, Derivation.smul_apply, hdO, if_pos rfl, smul_eq_mul, mul_one]
    · intro l _ hl; split_ifs
      · rw [Derivation.smul_apply, hdO, if_neg hl, smul_zero]
      · rfl
    · intro h'; exact absurd (Finset.mem_univ j) h'
    · intro i _; split_ifs with hi
      · rw [Derivation.smul_apply, hdI i hi, smul_zero]
      · rfl
  · unfold omegaConstantPart
    rw [derivation_finsetSum_apply, Finset.sum_eq_single j]
    · rw [if_pos hj, Derivation.smul_apply, hdO, if_pos rfl, smul_eq_mul, mul_one]
    · intro l _ hl; split_ifs
      · rw [Derivation.smul_apply, hdO, if_neg hl, smul_zero]
      · rfl
    · intro h'; exact absurd (Finset.mem_univ j) h'
  · unfold rescalingCorrectionPart
    rw [Derivation.add_apply, derivation_finsetSum_apply, derivation_finsetSum_apply, Finset.sum_eq_zero, zero_add,
      Finset.sum_eq_single j]
    · rw [if_pos hj, Derivation.smul_apply, hdO, if_pos rfl, smul_eq_mul, mul_one]
    · intro l _ hl; split_ifs
      · rw [Derivation.smul_apply, hdO, if_neg hl, smul_zero]
      · rfl
    · intro h'; exact absurd (Finset.mem_univ j) h'
    · intro i _; split_ifs with hi
      · rw [Derivation.smul_apply, hdI i hi, smul_zero]
      · rfl

end GoodnessData

end Foliation.Curves.LocalToGlobal
