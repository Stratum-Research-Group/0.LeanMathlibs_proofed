import Foliation.Curves.LocalToGlobal.GoodnessProofData

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.ThickTowers Local.BoundedCase LocalToGlobal

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

variable (S : StrictHenselianSetting k Ω E) (Ch : ExpansionChoices S) (s0 M : ℝ)

noncomputable def residueDerivationLift : Derivation k E E := ∑ p, S.residueEvalInv (S.residueEval (S.derivCoordCoeff p)) • S.coordDerivationScaled (S.scaleExponent s0 M) p

noncomputable def omegaEulerDerivation (i : Fin S.dim) : Derivation k E E := S.scaledParam (S.scaleExponent s0 M) i • S.scaledParamDerivation (S.scaleExponent s0 M) i

noncomputable def omegaLinearPart (t : E) : Derivation k E E :=
  (∑ i : Fin S.dim, if (i : ℕ) < S.numRoots then (t * S.residueEvalInv (S.derivParamLogResidue i)) • omegaEulerDerivation S s0 M i else 0) +
  ∑ l : Fin S.dim, if S.numRoots ≤ (l : ℕ) then
    (∑ l' : Fin S.dim, if S.numRoots ≤ (l' : ℕ) then
      t * S.liftedMonomial (S.scaleExponent s0 M l' - S.scaleExponent s0 M l) * Ch.derivParamExpansionBlock l l' * S.scaledParam (S.scaleExponent s0 M) l' else 0) •
      S.scaledParamDerivation (S.scaleExponent s0 M) l else 0

noncomputable def omegaConstantPart (t : E) : Derivation k E E :=
  ∑ l : Fin S.dim, if S.numRoots ≤ (l : ℕ) then (t * S.liftedMonomial (-(S.scaleExponent s0 M l)) * S.residueEvalInv (S.derivParamResidue l)) • S.scaledParamDerivation (S.scaleExponent s0 M) l
    else 0

noncomputable def rescalingCorrectionPart (t : E) : Derivation k E E :=
  (∑ i : Fin S.dim, if (i : ℕ) < S.numRoots then (t * S.residueEvalInv (S.monomialLogDerivative (S.scaleExponent s0 M i))) • omegaEulerDerivation S s0 M i else 0) +
  ∑ l : Fin S.dim, if S.numRoots ≤ (l : ℕ) then
    (t * S.residueEvalInv (S.monomialLogDerivative (S.scaleExponent s0 M l)) * S.scaledParam (S.scaleExponent s0 M) l) • S.scaledParamDerivation (S.scaleExponent s0 M) l else 0

theorem smul_normalizedDerivationPrincipalPart_decomposition (t : E) : t • S.normalizedDerivationPrincipalPart Ch s0 M =
    t • residueDerivationLift S s0 M + omegaLinearPart S Ch s0 M t + omegaConstantPart S s0 M t - rescalingCorrectionPart S s0 M t := by
  unfold StrictHenselianSetting.normalizedDerivationPrincipalPart omegaLinearPart omegaConstantPart rescalingCorrectionPart residueDerivationLift omegaEulerDerivation
  simp only [smul_add, Finset.smul_sum, smul_ite, smul_zero]
  have hB : (∑ i : Fin S.dim, if (i : ℕ) < S.numRoots then
      t • (((S.residueEvalInv (S.derivParamLogResidue i) - S.residueEvalInv (S.monomialLogDerivative (S.scaleExponent s0 M i))) * S.scaledParam (S.scaleExponent s0 M) i) • S.scaledParamDerivation (S.scaleExponent s0 M) i)
      else 0) =
      (∑ i : Fin S.dim, if (i : ℕ) < S.numRoots then
        (t * S.residueEvalInv (S.derivParamLogResidue i)) • S.scaledParam (S.scaleExponent s0 M) i • S.scaledParamDerivation (S.scaleExponent s0 M) i else 0) -
      ∑ i : Fin S.dim, if (i : ℕ) < S.numRoots then
        (t * S.residueEvalInv (S.monomialLogDerivative (S.scaleExponent s0 M i))) • S.scaledParam (S.scaleExponent s0 M) i • S.scaledParamDerivation (S.scaleExponent s0 M) i else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · rw [smul_smul, smul_smul, smul_smul, ← sub_smul]; congr 1; ring
    · simp
  have hC : (∑ l : Fin S.dim, if S.numRoots ≤ (l : ℕ) then
      t • ((S.liftedMonomial (-(S.scaleExponent s0 M l)) * S.residueEvalInv (S.derivParamResidue l) +
        (∑ l' : Fin S.dim, if S.numRoots ≤ (l' : ℕ) then
          S.liftedMonomial (S.scaleExponent s0 M l' - S.scaleExponent s0 M l) * Ch.derivParamExpansionBlock l l' * S.scaledParam (S.scaleExponent s0 M) l' else 0) -
        S.residueEvalInv (S.monomialLogDerivative (S.scaleExponent s0 M l)) * S.scaledParam (S.scaleExponent s0 M) l) • S.scaledParamDerivation (S.scaleExponent s0 M) l) else 0) =
      (∑ l : Fin S.dim, if S.numRoots ≤ (l : ℕ) then
        (∑ l' : Fin S.dim, if S.numRoots ≤ (l' : ℕ) then
          t * S.liftedMonomial (S.scaleExponent s0 M l' - S.scaleExponent s0 M l) * Ch.derivParamExpansionBlock l l' * S.scaledParam (S.scaleExponent s0 M) l' else 0) •
          S.scaledParamDerivation (S.scaleExponent s0 M) l else 0) +
      (∑ l : Fin S.dim, if S.numRoots ≤ (l : ℕ) then
        (t * S.liftedMonomial (-(S.scaleExponent s0 M l)) * S.residueEvalInv (S.derivParamResidue l)) • S.scaledParamDerivation (S.scaleExponent s0 M) l else 0) -
      ∑ l : Fin S.dim, if S.numRoots ≤ (l : ℕ) then
        (t * S.residueEvalInv (S.monomialLogDerivative (S.scaleExponent s0 M l)) * S.scaledParam (S.scaleExponent s0 M) l) • S.scaledParamDerivation (S.scaleExponent s0 M) l else 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs
    · rw [smul_smul, ← add_smul, ← sub_smul]
      congr 1
      have : t * (∑ x : Fin S.dim, if S.numRoots ≤ (x : ℕ) then
          S.liftedMonomial (S.scaleExponent s0 M x - S.scaleExponent s0 M l) * Ch.derivParamExpansionBlock l x * S.scaledParam (S.scaleExponent s0 M) x else 0) =
          ∑ x : Fin S.dim, if S.numRoots ≤ (x : ℕ) then
          t * S.liftedMonomial (S.scaleExponent s0 M x - S.scaleExponent s0 M l) * Ch.derivParamExpansionBlock l x * S.scaledParam (S.scaleExponent s0 M) x else 0 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
      rw [← this]; ring
    · simp
  rw [hB, hC]
  abel

end Foliation.Curves.LocalToGlobal
