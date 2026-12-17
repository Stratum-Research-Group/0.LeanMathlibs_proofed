import Foliation.Curves.LocalToGlobal.DerivationFormulaModule

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.BoundedCase CoordinateDerivation ChartDerivationExponent StrictHenselianSetting HenselisationDerivation

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

namespace DerivationFormula

variable (S : StrictHenselianSetting k Ω E)

noncomputable def tauCoeffRemainder (p : S.CoordIndex) : E := S.derivCoordCoeff p - S.residueEvalInv (S.residueEval (S.derivCoordCoeff p))

noncomputable def xpowLogDerivRat (M : Fin S.dim → ℝ) (p : S.CoordIndex) (i : Fin S.dim) : ℚ := by
  classical exact
  if h : ∃ q : ℚ, derivationToFun (S.coordDerivation p) (S.frame.valuePow (M i)) = q * S.frame.valuePow (M i) then h.choose else 0

noncomputable def remainderLogDerivSum (M : Fin S.dim → ℝ) (i : Fin S.dim) : E := ∑ p, tauCoeffRemainder S p * (xpowLogDerivRat S M p i : E)

noncomputable def leadingOmegaCoeff (Ch : ExpansionChoices S) (M : Fin S.dim → ℝ) (i : Fin S.dim) : E :=
  if (i : ℕ) < S.numRoots then (S.residueEvalInv (S.derivParamLogResidue i) - S.residueEvalInv (S.monomialLogDerivative (M i))) * S.scaledParam M i
  else S.liftedMonomial (-(M i)) * S.residueEvalInv (S.derivParamResidue i) +
    (∑ l' : Fin S.dim, if S.numRoots ≤ (l' : ℕ) then S.liftedMonomial (M l' - M i) * Ch.derivParamExpansionBlock i l' * S.scaledParam M l' else 0) -
    S.residueEvalInv (S.monomialLogDerivative (M i)) * S.scaledParam M i

noncomputable def omegaCoeffRemainder (Ch : ExpansionChoices S) (M : Fin S.dim → ℝ) (i : Fin S.dim) : E :=
  S.normalizedDerivation (S.scaledParam M i) - leadingOmegaCoeff S Ch M i

variable {S}

theorem normalizedDerivationPrincipalPart_eq_sum (Ch : ExpansionChoices S) (s0 M : ℝ) : S.normalizedDerivationPrincipalPart Ch s0 M =
    (∑ p : S.CoordIndex, S.residueEvalInv (S.residueEval (S.derivCoordCoeff p)) • S.coordDerivationScaled (S.scaleExponent s0 M) p) +
      ∑ i, leadingOmegaCoeff S Ch (S.scaleExponent s0 M) i • S.scaledParamDerivation (S.scaleExponent s0 M) i := by
  unfold normalizedDerivationPrincipalPart
  rw [add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold leadingOmegaCoeff
  by_cases hi : (i : ℕ) < S.numRoots
  · rw [if_pos hi, if_pos hi, if_neg (not_le.2 hi), add_zero]
  · rw [if_neg hi, if_neg hi, if_pos (not_lt.1 hi), zero_add]

section Decomp
variable (hS : S.IsStandard) (hL1 : CoefficientFieldLifts S) (hDer : DualDerivationsExist S)
include hS hL1 hDer

theorem normalizedDerivation_sub_normalizedDerivationPrincipalPart_eq (Ch : ExpansionChoices S) (s0 M : ℝ) (hMG : ∀ i, S.scaleExponent s0 M i ∈ divisibleValueGroup S.residueField) :
    S.normalizedDerivation - S.normalizedDerivationPrincipalPart Ch s0 M =
      (∑ p, tauCoeffRemainder S p • S.coordDerivationScaled (S.scaleExponent s0 M) p) + ∑ i, omegaCoeffRemainder S Ch (S.scaleExponent s0 M) i • S.scaledParamDerivation (S.scaleExponent s0 M) i := by
  conv_lhs => rw [normalizedDerivation_eq_sum_coordDerivationScaled_scaledParamDerivation hS hL1 hDer hMG, normalizedDerivationPrincipalPart_eq_sum]
  unfold tauCoeffRemainder omegaCoeffRemainder
  simp only [sub_smul, Finset.sum_sub_distrib]
  abel

end Decomp

end DerivationFormula

end Foliation.Curves.LocalToGlobal

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.BoundedCase CoordinateDerivation ChartDerivationExponent StrictHenselianSetting HenselisationDerivation

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

namespace DerivationFormula

variable {S : StrictHenselianSetting k Ω E}

theorem ratCast_mem_Ka (q : ℚ) : (q : Ω) ∈ algClosureInCompletion S.residueField := SubfieldClass.ratCast_mem _ q

section Coef
variable (hS : S.IsStandard) (hL1 : CoefficientFieldLifts S) (hDer : DualDerivationsExist S) {M : Fin S.dim → ℝ} (hMG : ∀ i, M i ∈ divisibleValueGroup S.residueField)
include hS hL1 hDer hMG

theorem xpowLogDerivRat_spec (p : S.CoordIndex) (i : Fin S.dim) :
    derivationToFun (S.coordDerivation p) (S.frame.valuePow (M i)) = (xpowLogDerivRat S M p i : Ω) * S.frame.valuePow (M i) := by
  have : CharZero k := hS.charZero
  have hex := exists_rat_derivationToFun_xpow (S.coordDerivation p) (ChartDerivationExponent.isMonomialFrame_Fr hS) (coordDerivation_isDualCoordinateDerivation hS p).onMonomialCoords (hMG i)
  unfold xpowLogDerivRat; rw [dif_pos hex]; exact hex.choose_spec

theorem coordDerivationScaled_X (p : S.CoordIndex) (i : Fin S.dim) :
    S.coordDerivationScaled M p (S.liftedMonomial (M i)) = (xpowLogDerivRat S M p i : E) * S.liftedMonomial (M i) := by
  obtain ⟨hXF, hXe⟩ := liftedMonomial_spec hS hL1 (hMG i)
  rw [(coordDerivationScaled_apply_of_mem_liftFieldAlgClosure hS hL1 hDer hMG p hXF).1, hXe, xpowLogDerivRat_spec hS hL1 hDer hMG,
    DerivationFormula.up_mul hS hL1 (ratCast_mem_Ka (S := S) _) ((ChartDerivationExponent.isMonomialFrame_Fr hS).valuePow_mem _ (hMG i)), up_ratCast hS hL1]
  rfl

theorem normalizedDerivation_X (i : Fin S.dim) :
    S.normalizedDerivation (S.liftedMonomial (M i)) = (∑ p, S.derivCoordCoeff p * (xpowLogDerivRat S M p i : E)) * S.liftedMonomial (M i) := by
  conv_lhs => rw [normalizedDerivation_eq_sum_coordDerivationScaled_scaledParamDerivation hS hL1 hDer hMG]
  rw [Derivation.add_apply, Local.Derivations.derivation_finset_sum_apply, Local.Derivations.derivation_finset_sum_apply]
  simp only [Derivation.smul_apply, smul_eq_mul]
  have h2 : ∑ j, S.normalizedDerivation (S.scaledParam M j) * S.scaledParamDerivation M j (S.liftedMonomial (M i)) = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [scaledParamDerivation_eq_zero_of_mem_liftFieldAlgClosure hS hL1 hDer hMG j (liftedMonomial_spec hS hL1 (hMG i)).1, mul_zero]
  rw [h2, add_zero, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [coordDerivationScaled_X hS hL1 hDer hMG]; ring

theorem up_ell_eq_sum (i : Fin S.dim) :
    S.residueEvalInv (S.monomialLogDerivative (M i)) = ∑ p, S.residueEvalInv (S.residueEval (S.derivCoordCoeff p)) * (xpowLogDerivRat S M p i : E) := by
  have hxK : S.frame.valuePow (M i) ∈ algClosureInCompletion S.residueField := (ChartDerivationExponent.isMonomialFrame_Fr hS).valuePow_mem _ (hMG i)
  have hxne : S.frame.valuePow (M i) ≠ 0 := (ChartDerivationExponent.isMonomialFrame_Fr hS).valuePow_ne_zero _ (hMG i)
  have hfK : ∀ p, S.residueEval (S.derivCoordCoeff p) ∈ algClosureInCompletion S.residueField := fun p => residueEval_mem_Ka hS (derivCoordCoeff_mem_kummerNormalization hS p)
  have hell : S.monomialLogDerivative (M i) = ∑ p, S.residueEval (S.derivCoordCoeff p) * (xpowLogDerivRat S M p i : Ω) := by
    unfold monomialLogDerivative
    rw [div_eq_iff hxne, derivationToFun_eq_apply _ hxK]
    unfold StrictHenselianSetting.residueDerivation
    rw [Local.Derivations.derivation_finset_sum_apply]
    push_cast
    simp only [Pi.smul_apply, smul_eq_mul, MulMemClass.coe_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [coe_toAlgClosureInCompletion_of_mem (hfK p), ← derivationToFun_eq_apply _ hxK, xpowLogDerivRat_spec hS hL1 hDer hMG]; ring
  rw [hell, DerivationFormula.up_sum hS hL1 _ _ (fun p _ => (algClosureInCompletion S.residueField).mul_mem (hfK p) (ratCast_mem_Ka _))]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [DerivationFormula.up_mul hS hL1 (hfK p) (ratCast_mem_Ka _), up_ratCast hS hL1]

theorem n_eq_X_mul_omega (i : Fin S.dim) : S.regularParams i = S.liftedMonomial (M i) * S.scaledParam M i := by
  unfold scaledParam; field_simp [DerivationFormula.X_ne_zero hS hL1 (hMG i)]

theorem normalizedDerivation_omega (i : Fin S.dim) :
    S.normalizedDerivation (S.scaledParam M i) = S.normalizedDerivation (S.regularParams i) / S.liftedMonomial (M i) - S.scaledParam M i * ∑ p, S.derivCoordCoeff p * (xpowLogDerivRat S M p i : E) := by
  have hXne := DerivationFormula.X_ne_zero hS hL1 (hMG i)
  have h := congrArg S.normalizedDerivation (n_eq_X_mul_omega hS hL1 hDer hMG i)
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, normalizedDerivation_X hS hL1 hDer hMG] at h
  rw [eq_sub_iff_add_eq, eq_div_iff hXne, h]
  ring

theorem remainderLogDerivSum_eq (i : Fin S.dim) :
    remainderLogDerivSum S M i = (∑ p, S.derivCoordCoeff p * (xpowLogDerivRat S M p i : E)) - ∑ p, S.residueEvalInv (S.residueEval (S.derivCoordCoeff p)) * (xpowLogDerivRat S M p i : E) := by
  unfold remainderLogDerivSum tauCoeffRemainder
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  ring

theorem normalizedDerivation_n (i : Fin S.dim) : S.normalizedDerivation (S.regularParams i) = S.derivParamLogCoeff i * S.regularParams i := by
  unfold derivParamLogCoeff
  by_cases h : S.regularParams i = 0
  · rw [h, map_zero, mul_zero]
  · rw [div_mul_cancel₀ _ h]

theorem omegaCoeffRemainder_of_lt (Ch : ExpansionChoices S) (hCh : Ch.IsValid) (i : Fin S.dim) (hi : (i : ℕ) < S.numRoots) :
    omegaCoeffRemainder S Ch M i = S.scaledParam M i * ((∑ j, S.regularParams j * Ch.derivParamLogCoeffExpansion i j) - remainderLogDerivSum S M i) := by
  have hXne := DerivationFormula.X_ne_zero hS hL1 (hMG i)
  unfold omegaCoeffRemainder leadingOmegaCoeff
  rw [if_pos hi, normalizedDerivation_omega hS hL1 hDer hMG, normalizedDerivation_n hS hL1 hDer hMG, hCh.derivParamLogCoeff_expansion i hi, remainderLogDerivSum_eq hS hL1 hDer hMG,
    up_ell_eq_sum hS hL1 hDer hMG, n_eq_X_mul_omega hS hL1 hDer hMG i]
  field_simp
  ring

theorem n_div_X (j i : Fin S.dim) : S.regularParams j / S.liftedMonomial (M i) = S.liftedMonomial (M j - M i) * S.scaledParam M j := by
  rw [DerivationFormula.X_sub hS hL1 (hMG j) (hMG i), n_eq_X_mul_omega hS hL1 hDer hMG j]
  field_simp [DerivationFormula.X_ne_zero hS hL1 (hMG i)]

theorem n_mul_n_div_X (j j' i : Fin S.dim) :
    S.regularParams j * S.regularParams j' / S.liftedMonomial (M i) = S.liftedMonomial (M j + M j' - M i) * (S.scaledParam M j * S.scaledParam M j') := by
  rw [DerivationFormula.X_sub hS hL1 (add_mem (hMG j) (hMG j')) (hMG i), DerivationFormula.X_add hS hL1 (hMG j) (hMG j'),
    n_eq_X_mul_omega hS hL1 hDer hMG j, n_eq_X_mul_omega hS hL1 hDer hMG j']
  field_simp [DerivationFormula.X_ne_zero hS hL1 (hMG i)]

theorem omegaCoeffRemainder_of_le (Ch : ExpansionChoices S) (hCh : Ch.IsValid) (l : Fin S.dim) (hl : S.numRoots ≤ (l : ℕ)) :
    omegaCoeffRemainder S Ch M l = (∑ i : Fin S.dim, if (i : ℕ) < S.numRoots then S.liftedMonomial (M i - M l) * S.scaledParam M i * Ch.derivParamExpansionLinear l i else 0) +
                       (∑ l' : Fin S.dim, ∑ l'' : Fin S.dim, if S.numRoots ≤ (l' : ℕ) ∧ S.numRoots ≤ (l'' : ℕ) then
                         S.liftedMonomial (M l' + M l'' - M l) * (S.scaledParam M l' * S.scaledParam M l'') * Ch.derivParamExpansionQuadratic l l' l'' else 0) -
                       S.scaledParam M l * remainderLogDerivSum S M l := by
  have hXne := DerivationFormula.X_ne_zero hS hL1 (hMG l)
  unfold omegaCoeffRemainder leadingOmegaCoeff
  rw [if_neg (not_lt.2 hl), normalizedDerivation_omega hS hL1 hDer hMG, show S.normalizedDerivation (S.regularParams l) = S.derivParam l from rfl, hCh.derivParam_expansion l hl,
    remainderLogDerivSum_eq hS hL1 hDer hMG, up_ell_eq_sum hS hL1 hDer hMG]
  rw [add_div, add_div, add_div, Finset.sum_div, Finset.sum_div, Finset.sum_div]
  have e1 : ∀ l' : Fin S.dim, (if S.numRoots ≤ (l' : ℕ) then Ch.derivParamExpansionBlock l l' * S.regularParams l' else 0) / S.liftedMonomial (M l) =
      if S.numRoots ≤ (l' : ℕ) then S.liftedMonomial (M l' - M l) * Ch.derivParamExpansionBlock l l' * S.scaledParam M l' else 0 := by
    intro l'; split_ifs
    · rw [mul_div_assoc, n_div_X hS hL1 hDer hMG]; ring
    · rw [zero_div]
  have e2 : ∀ i : Fin S.dim, (if (i : ℕ) < S.numRoots then S.regularParams i * Ch.derivParamExpansionLinear l i else 0) / S.liftedMonomial (M l) =
      if (i : ℕ) < S.numRoots then S.liftedMonomial (M i - M l) * S.scaledParam M i * Ch.derivParamExpansionLinear l i else 0 := by
    intro i; split_ifs
    · rw [mul_comm, mul_div_assoc, n_div_X hS hL1 hDer hMG]; ring
    · rw [zero_div]
  have e3 : ∀ l' : Fin S.dim, (∑ l'' : Fin S.dim, if S.numRoots ≤ (l' : ℕ) ∧ S.numRoots ≤ (l'' : ℕ) then
      S.regularParams l' * S.regularParams l'' * Ch.derivParamExpansionQuadratic l l' l'' else 0) / S.liftedMonomial (M l) =
      ∑ l'' : Fin S.dim, if S.numRoots ≤ (l' : ℕ) ∧ S.numRoots ≤ (l'' : ℕ) then
        S.liftedMonomial (M l' + M l'' - M l) * (S.scaledParam M l' * S.scaledParam M l'') * Ch.derivParamExpansionQuadratic l l' l'' else 0 := by
    intro l'
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun l'' _ => ?_
    split_ifs
    · rw [mul_comm, mul_div_assoc, n_mul_n_div_X hS hL1 hDer hMG]; ring
    · rw [zero_div]
  simp only [e1, e2, e3]
  rw [DerivationFormula.X_neg hS hL1 (hMG l)]
  field_simp
  ring

end Coef

end DerivationFormula

end Foliation.Curves.LocalToGlobal
