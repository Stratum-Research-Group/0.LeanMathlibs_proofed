import Foliation.Curves.LocalToGlobal.LinearPartCoefficients

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.ThickTowers Local.BoundedCase LocalToGlobal

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

variable {S : StrictHenselianSetting k Ω E}

namespace GoodnessData

variable {Ch : ExpansionChoices S} {Cq : Ω → ℝ} {c : TowerChart S.frame S.extendedTower} {s0 M γT : ℝ}
variable (H : GoodnessData S Ch Cq c s0 M γT)
include H

theorem omegaEulerDerivation_apply_omega (i j : Fin S.dim) :
    omegaEulerDerivation S s0 M i (S.scaledParam (S.scaleExponent s0 M) j) = if i = j then S.scaledParam (S.scaleExponent s0 M) i else 0 := by
  show S.scaledParam (S.scaleExponent s0 M) i * S.scaledParamDerivation (S.scaleExponent s0 M) i (S.scaledParam (S.scaleExponent s0 M) j) = _
  rw [(H.scaledParamDerivation_Mv_spec i).2 j]; split_ifs <;> simp

theorem omegaEulerDerivation_apply_of_mem_liftFieldAlgClosure (i : Fin S.dim) {h : E} (hh : h ∈ S.liftFieldAlgClosure) : omegaEulerDerivation S s0 M i h = 0 := by
  show S.scaledParam (S.scaleExponent s0 M) i * S.scaledParamDerivation (S.scaleExponent s0 M) i h = 0
  rw [H.scaledParamDerivation_apply_of_mem_liftFieldAlgClosure i hh, mul_zero]

theorem V0_apply_of_mem_liftFieldAlgClosure (t : E) {h : E} (hh : h ∈ S.liftFieldAlgClosure) : omegaLinearPart S Ch s0 M t h = 0 := by
  unfold omegaLinearPart
  rw [Derivation.add_apply, derivation_finsetSum_apply, derivation_finsetSum_apply]
  rw [Finset.sum_eq_zero fun i _ => ?_, Finset.sum_eq_zero fun l _ => ?_, add_zero]
  · split_ifs
    · rw [Derivation.smul_apply, H.scaledParamDerivation_apply_of_mem_liftFieldAlgClosure l hh, smul_zero]
    · rfl
  · split_ifs
    · rw [Derivation.smul_apply, H.omegaEulerDerivation_apply_of_mem_liftFieldAlgClosure i hh, smul_zero]
    · rfl

theorem up_linearPartCoeff_eq_zero_of_ne {j l : Fin S.dim} (hj : (j : ℕ) < S.numRoots) (hl : l ≠ j) : S.residueEvalInv (linearPartCoeff S s0 M j l) = 0 := by
  unfold linearPartCoeff; rw [if_pos hj, if_neg hl, up_zero H.b2L1 H.isStd]

theorem up_linearPartCoeff_eq_zero_of_not_lt {j l : Fin S.dim} (hj : ¬ (j : ℕ) < S.numRoots) (hl : ¬ S.numRoots ≤ (l : ℕ)) :
    S.residueEvalInv (linearPartCoeff S s0 M j l) = 0 := by
  unfold linearPartCoeff; rw [if_neg hj, if_neg hl, up_zero H.b2L1 H.isStd]

theorem V0_apply_omega (hB : S.NoNonzeroParamResidue) (j : Fin S.dim) :
    omegaLinearPart S Ch s0 M (S.liftedMonomial (-s0)) (S.scaledParam (S.scaleExponent s0 M) j) =
                   ∑ l, S.residueEvalInv (linearPartCoeff S s0 M j l) * S.scaledParam (S.scaleExponent s0 M) l := by
  classical
  unfold omegaLinearPart
  rw [Derivation.add_apply, derivation_finsetSum_apply, derivation_finsetSum_apply]
  by_cases hj : (j : ℕ) < S.numRoots
  · rw [Finset.sum_eq_single j, Finset.sum_eq_zero, Finset.sum_eq_single j]
    · rw [if_pos hj, Derivation.smul_apply, H.omegaEulerDerivation_apply_omega, if_pos rfl, smul_eq_mul, add_zero,
        H.x_neg_mul_up_derivParamLogResidue_eq hj]
    · intro l _ hl; rw [H.up_linearPartCoeff_eq_zero_of_ne hj hl, zero_mul]
    · intro h; exact absurd (Finset.mem_univ j) h
    · intro l _
      split_ifs with hl
      · rw [Derivation.smul_apply, (H.scaledParamDerivation_Mv_spec l).2 j, if_neg (by rintro rfl; omega), smul_zero]
      · rfl
    · intro i _ hi
      split_ifs
      · rw [Derivation.smul_apply, H.omegaEulerDerivation_apply_omega, if_neg hi, smul_zero]
      · rfl
    · intro h; exact absurd (Finset.mem_univ j) h
  · have hj' : S.numRoots ≤ (j : ℕ) := by omega
    rw [Finset.sum_eq_zero, Finset.sum_eq_single j, zero_add]
    · rw [if_pos hj', Derivation.smul_apply, (H.scaledParamDerivation_Mv_spec j).2 j, if_pos rfl, smul_eq_mul, mul_one]
      refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs with hl
      · rw [H.x_neg_mul_x_mul_bco_eq hB hj' hl]
      · rw [H.up_linearPartCoeff_eq_zero_of_not_lt hj hl, zero_mul]
    · intro l _ hl
      split_ifs
      · rw [Derivation.smul_apply, (H.scaledParamDerivation_Mv_spec l).2 j, if_neg hl, smul_zero]
      · rfl
    · intro h; exact absurd (Finset.mem_univ j) h
    · intro i _
      split_ifs with hi
      · rw [Derivation.smul_apply, H.omegaEulerDerivation_apply_omega, if_neg (by rintro rfl; omega), smul_zero]
      · rfl

end GoodnessData

end Foliation.Curves.LocalToGlobal
