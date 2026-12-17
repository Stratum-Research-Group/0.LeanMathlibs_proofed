import Foliation.Curves.LocalToGlobal.LinearPartOnOmega

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.ThickTowers Local.BoundedCase LocalToGlobal

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

variable {S : StrictHenselianSetting k Ω E}

noncomputable def linearPartMatrix (S : StrictHenselianSetting k Ω E) (s0 M : ℝ) : Matrix (Fin S.dim) (Fin S.dim) Ω := Matrix.of (linearPartCoeff S s0 M)

namespace GoodnessData

variable {Ch : ExpansionChoices S} {Cq : Ω → ℝ} {c : TowerChart S.frame S.extendedTower} {s0 M γT : ℝ}
variable (H : GoodnessData S Ch Cq c s0 M γT)
include H

theorem linearPartMatrix_pow_apply_mem (hB : S.NoNonzeroParamResidue) (N : ℕ) (j l : Fin S.dim) : (linearPartMatrix S s0 M ^ N) j l ∈ c.stageRing S.extendedTower.numBlocks := by
  induction N generalizing j l with
  | zero =>
    rw [pow_zero, Matrix.one_apply]; split_ifs
    · exact (c.stageRing S.extendedTower.numBlocks).one_mem
    · exact (c.stageRing S.extendedTower.numBlocks).zero_mem
  | succ N ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact (c.stageRing S.extendedTower.numBlocks).sum_mem fun m _ => (c.stageRing S.extendedTower.numBlocks).mul_mem (ih j m) (H.linearPartCoeff_mem hB m l)

theorem omega_mem_R (j : Fin S.dim) : S.scaledParam (S.scaleExponent s0 M) j ∈ S.chartScaledHenselization c (S.scaleExponent s0 M) := LocalToGlobal.omega_mem_R c _ j

theorem omega_mem_Pw (j : Fin S.dim) : S.scaledParam (S.scaleExponent s0 M) j ∈ S.positiveValuationSet := by
  show ‖S.residueEval (S.scaledParam (S.scaleExponent s0 M) j)‖ < 1
  rw [ev_omega_eq_zero H.b2L2 H.b2D5 H.isChart H.Mv_mem_divisibleValueGroup_and_Lat j, norm_zero]; exact zero_lt_one

theorem V0_iterate_apply_omega (hB : S.NoNonzeroParamResidue) (N : ℕ) (j : Fin S.dim) :
    (⇑(omegaLinearPart S Ch s0 M (S.liftedMonomial (-s0))))^[N] (S.scaledParam (S.scaleExponent s0 M) j) =
      ∑ l, S.residueEvalInv ((linearPartMatrix S s0 M ^ N) j l) * S.scaledParam (S.scaleExponent s0 M) l := by
  classical
  induction N generalizing j with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, Matrix.one_apply]
    rw [Finset.sum_eq_single j]
    · rw [if_pos rfl, up_one H.b2L1 H.isStd, one_mul]
    · intro l _ hl; rw [if_neg (Ne.symm hl), up_zero H.b2L1 H.isStd, zero_mul]
    · intro h; exact absurd (Finset.mem_univ j) h
  | succ N ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    have hK : ∀ l, (linearPartMatrix S s0 M ^ N) j l ∈ algClosureInCompletion S.residueField := fun l => H.mem_Ka_of_mem_R_J (H.linearPartMatrix_pow_apply_mem hB N j l)
    have hK' : ∀ l m, linearPartCoeff S s0 M l m ∈ algClosureInCompletion S.residueField := fun l m => H.mem_Ka_of_mem_R_J (H.linearPartCoeff_mem hB l m)
    have step : ∀ l, omegaLinearPart S Ch s0 M (S.liftedMonomial (-s0)) (S.residueEvalInv ((linearPartMatrix S s0 M ^ N) j l) * S.scaledParam (S.scaleExponent s0 M) l) =
        ∑ m, S.residueEvalInv ((linearPartMatrix S s0 M ^ N) j l) * S.residueEvalInv (linearPartCoeff S s0 M l m) * S.scaledParam (S.scaleExponent s0 M) m := by
      intro l
      rw [Derivation.leibniz, H.V0_apply_of_mem_liftFieldAlgClosure _ (up_mem_liftFieldAlgClosure H.b2L1 (hK l)), smul_zero, add_zero, smul_eq_mul,
        H.V0_apply_omega hB l, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => by ring
    simp_rw [step]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_mul, pow_succ, Matrix.mul_apply]
    have e2 : ∑ l, (linearPartMatrix S s0 M ^ N) j l * linearPartMatrix S s0 M l m = ∑ l, (linearPartMatrix S s0 M ^ N) j l * linearPartCoeff S s0 M l m := rfl
    rw [e2, up_sum H.isStd H.b2L1 _ _ fun l _ => (algClosureInCompletion S.residueField).mul_mem (hK l) (hK' l m)]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [up_mul H.b2L1 H.isStd (hK l) (hK' l m)]

theorem mem_Pw_of_sum_mul_omega_mem_maxIdealSqSet (cf : Fin S.dim → E) (hcf : ∀ l, cf l ∈ S.chartScaledHenselization c (S.scaleExponent s0 M))
    (h : ∑ l, cf l * S.scaledParam (S.scaleExponent s0 M) l ∈ S.maxIdealSqSet (S.chartScaledHenselization c (S.scaleExponent s0 M))) (l : Fin S.dim) :
    cf l ∈ S.positiveValuationSet := by
  classical
  have hR := H.isHenselianLocalAt_R_Mv
  set D := S.scaledParamDerivation (S.scaleExponent s0 M) l
  have hD := derivation_apply_mem_pw_of_mem_maxIdealSqSet hR D (H.scaledParamDerivation_mem_R l) h
  have e : D (∑ m, cf m * S.scaledParam (S.scaleExponent s0 M) m) =
      cf l + ∑ m, S.scaledParam (S.scaleExponent s0 M) m * D (cf m) := by
    rw [map_sum]
    simp only [Derivation.leibniz, smul_eq_mul, D, (H.scaledParamDerivation_Mv_spec l).2]
    rw [Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single l]
    · simp
    · intro m _ hm; rw [if_neg (Ne.symm hm), mul_zero]
    · intro h'; exact absurd (Finset.mem_univ l) h'
  have hsum := sum_mem_and_mem_pw_of_isHenselianLocalAt hR Finset.univ (fun m => S.scaledParam (S.scaleExponent s0 M) m * D (cf m)) fun m _ =>
    ⟨(S.chartScaledHenselization c _).mul_mem (H.omega_mem_R m) (H.scaledParamDerivation_mem_R l _ (hcf m)),
      mul_mem_pw_right_of_isHenselianLocalAt hR (H.scaledParamDerivation_mem_R l _ (hcf m)) (H.omega_mem_R m) (H.omega_mem_Pw m)⟩
  have : cf l = D (∑ m, cf m * S.scaledParam (S.scaleExponent s0 M) m) - ∑ m, S.scaledParam (S.scaleExponent s0 M) m * D (cf m) := by
    rw [e]; ring
  rw [this]
  exact sub_mem_pw_of_isHenselianLocalAt hR hD.1 hD.2 hsum.1 hsum.2

theorem V0_mem_chartLogDerivations (hB : S.NoNonzeroParamResidue) : omegaLinearPart S Ch s0 M (S.liftedMonomial (-s0)) ∈ S.chartLogDerivations c (S.scaleExponent s0 M) := by
  unfold omegaLinearPart
  refine add_mem_logDerivations' (sum_mem_logDerivations' _ _ fun i _ => ?_) (sum_mem_logDerivations' _ _ fun l _ => ?_)
  · split_ifs with hi
    · rw [H.x_neg_mul_up_derivParamLogResidue_eq hi]; exact smul_mem_logDerivations' (H.omegaEulerDerivation_mem_chartLogDerivations hi) (H.up_mem_R_Mv (H.linearPartCoeff_mem hB i i))
    · exact zero_mem_logDerivations' _
  · split_ifs with hl
    · refine smul_mem_logDerivations' (H.scaledParamDerivation_mem_chartLogDerivations hl) ((S.chartScaledHenselization c _).sum_mem fun l' _ => ?_)
      split_ifs with hl'
      · rw [H.x_neg_mul_x_mul_bco_eq hB hl hl']
        exact (S.chartScaledHenselization c _).mul_mem (H.up_mem_R_Mv (H.linearPartCoeff_mem hB l l')) (H.omega_mem_R l')
      · exact (S.chartScaledHenselization c _).zero_mem
    · exact zero_mem_logDerivations' _

theorem V0_apply_mem_R (hB : S.NoNonzeroParamResidue) : ∀ h ∈ S.chartScaledHenselization c (S.scaleExponent s0 M), omegaLinearPart S Ch s0 M (S.liftedMonomial (-s0)) h ∈ S.chartScaledHenselization c (S.scaleExponent s0 M) :=
  (H.V0_mem_chartLogDerivations hB).1

theorem norm_linearPartMatrix_pow_lt_one_of_iterate_mem_maxIdealSqSet (hB : S.NoNonzeroParamResidue) {N : ℕ}
    (hN : ∀ s ∈ S.chartScaledHenselization c (S.scaleExponent s0 M), ‖S.residueEval s‖ < 1 →
      (⇑(omegaLinearPart S Ch s0 M (S.liftedMonomial (-s0))))^[N] s ∈ S.maxIdealSqSet (S.chartScaledHenselization c (S.scaleExponent s0 M))) (j l : Fin S.dim) :
    ‖(linearPartMatrix S s0 M ^ N) j l‖ < 1 := by
  have h := hN _ (H.omega_mem_R j) (H.omega_mem_Pw j)
  rw [H.V0_iterate_apply_omega hB N j] at h
  have := H.mem_Pw_of_sum_mul_omega_mem_maxIdealSqSet _ (fun l => H.up_mem_R_Mv (H.linearPartMatrix_pow_apply_mem hB N j l)) h l
  have e := ev_up H.b2L1 (H.mem_Ka_of_mem_R_J (H.linearPartMatrix_pow_apply_mem hB N j l))
  show ‖(linearPartMatrix S s0 M ^ N) j l‖ < 1
  rw [← e]; exact this

end GoodnessData

end Foliation.Curves.LocalToGlobal
