import Foliation.AllRanks.Local.TerminalCase.ResidueMatrixNonNilpotent
import Foliation.Curves.Local.ThickTowers.DerivationOrderOnFrameField

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.Local.Derivations Curves.Local.ThickTowers GoodLocus Splitting Statement Matrix
open Curves.Local.NormalModule
open TerminalCase

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem derivation_finsetSum_apply'' {ι : Type*} (s : Finset ι) (D : ι → Derivation k Ω Ω) (a : Ω) :
    (∑ i ∈ s, D i) a = ∑ i ∈ s, D i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, Derivation.add_apply, ih]

theorem hat_vecMul (A : AlgebroidData k Ω) (w : Fin A.ρ → Ω) (P : Matrix (Fin A.ρ) (Fin A.ρ) Ω) :
    A.anchor (w ᵥ* P) = ∑ m, w m • A.anchor (P m) := by
  simp only [AlgebroidData.anchor, Matrix.vecMul, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]

theorem connMatrixAt_vecMul {A : AlgebroidData k Ω} (M : AlgebroidModule A) (w : Fin A.ρ → Ω) (P : Matrix (Fin A.ρ) (Fin A.ρ) Ω) :
    M.connMatrixAt (w ᵥ* P) = ∑ m, w m • M.connMatrixAt (P m) := by
  simp only [AlgebroidModule.connMatrixAt, Matrix.vecMul, dotProduct, Finset.smul_sum, smul_smul, Finset.sum_smul]
  rw [Finset.sum_comm]

theorem entrywiseDeriv_sum {q : ℕ} {ι : Type*} (s : Finset ι) (w : ι → Ω) (D : ι → Derivation k Ω Ω)
    (P : Matrix (Fin q) (Fin q) Ω) : Statement.entrywiseDeriv (∑ m ∈ s, w m • D m) P = ∑ m ∈ s, w m • Statement.entrywiseDeriv (D m) P := by
  ext i j
  simp only [Statement.entrywiseDeriv, Matrix.sum_apply, Matrix.smul_apply, derivation_finsetSum_apply'', Derivation.smul_apply]

theorem gauge_sum {q : ℕ} {ι : Type*} (s : Finset ι) (w : ι → Ω) (D : ι → Derivation k Ω Ω)
    (B : ι → Matrix (Fin q) (Fin q) Ω) (P : Matrix (Fin q) (Fin q) Ω) :
    Statement.gaugeTransform (∑ m ∈ s, w m • D m) (∑ m ∈ s, w m • B m) P = ∑ m ∈ s, w m • Statement.gaugeTransform (D m) (B m) P := by
  simp only [Statement.gaugeTransform, entrywiseDeriv_sum, Matrix.mul_sum, Matrix.mul_smul, ← Finset.sum_add_distrib, ← smul_add,
    Matrix.sum_mul, Matrix.smul_mul]

theorem sum_smul_gauge_eq_gauge_vecMul {A : AlgebroidData k Ω} (M : AlgebroidModule A) (w : Fin A.ρ → Ω) (Pm : Matrix (Fin A.ρ) (Fin A.ρ) Ω)
    (P : Matrix (Fin M.rank) (Fin M.rank) Ω) :
    ∑ m, w m • Statement.gaugeTransform (A.anchor (Pm m)) (M.connMatrixAt (Pm m)) P = Statement.gaugeTransform (A.anchor (w ᵥ* Pm)) (M.connMatrixAt (w ᵥ* Pm)) P := by
  rw [hat_vecMul, connMatrixAt_vecMul, gauge_sum]

variable {Ξ : Type} [AddCommGroup Ξ]

theorem norm_le_one_of_mem_residueCoordAlgClosure {w : Ω} (hk1 : ∀ c ∈ residueCoordAlgClosure F, c ≠ 0 → ‖c‖ = 1) (hw : w ∈ residueCoordAlgClosure F) : ‖w‖ ≤ 1 := by
  by_cases h : w = 0
  · rw [h, norm_zero]; exact zero_le_one
  · exact (hk1 w hw h).le

theorem iInf_nu_eq_zero_of_residueCoordAlgClosure {ρ : ℕ} (hk1 : ∀ c ∈ residueCoordAlgClosure F, c ≠ 0 → ‖c‖ = 1) {w : Fin ρ → Ω}
    (hw : ∀ m, w m ∈ residueCoordAlgClosure F) (hw0 : w ≠ 0) : ⨅ j, addVal (w j) = 0 := by
  obtain ⟨j0, hj0⟩ : ∃ j, w j ≠ 0 := by
    by_contra h; push_neg at h; exact hw0 (funext h)
  apply le_antisymm
  · refine le_trans (iInf_le _ j0) (le_of_eq ?_)
    have h1 := hk1 _ (hw j0) hj0
    rw [nu_eq_addValReal hj0]; simp [addValReal, h1]
  · exact le_iInf fun j => (norm_le_one_iff_nu _).1 (norm_le_one_of_mem_residueCoordAlgClosure hk1 (hw j))

theorem tau_vecMul_frame_eq_zero (hStd : IsStandardFramedSetup K F) (D : TerminalCoordData k Ω Ξ) [Fintype Ξ] (hD : D.IsTerminalData F) (fr : TerminalFrame D)
    (hfr : fr.IsTerminalFrame F) {w : Fin D.algebroid.ρ → Ω} (hw : ∀ m, w m ∈ residueCoordAlgClosure F) (hw0 : w ≠ 0) :
    D.tauSeminorm F (w ᵥ* fr.scaledFrameMatrix F) = 0 := by
  have hk1 : ∀ c ∈ residueCoordAlgClosure F, c ≠ 0 → ‖c‖ = 1 := isTrivialNormOn_residueCoordAlgClosure hStd.2
  have h := (tau_isNorm K F hStd Ξ D hD).2.2.2.2 (fr.scaledFrameMatrix F) hfr.scaledFrameMatrix_isLatticeBasis w
  rw [h]; exact iInf_nu_eq_zero_of_residueCoordAlgClosure hk1 hw hw0

theorem vecMul_frame_ne_zero (D : TerminalCoordData k Ω Ξ) (fr : TerminalFrame D) (hfr : fr.IsTerminalFrame F) {w : Fin D.algebroid.ρ → Ω} (hw0 : w ≠ 0) :
    w ᵥ* fr.scaledFrameMatrix F ≠ 0 := by
  intro h
  apply hw0
  have hu := hfr.scaledFrameMatrix_isLatticeBasis.1
  have := congrArg (· ᵥ* (fr.scaledFrameMatrix F)⁻¹) h
  simp only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hu, Matrix.vecMul_one, Matrix.zero_vecMul] at this
  exact this

theorem phi_vecMul_frame_nonneg (hStd : IsStandardFramedSetup K F) (D : TerminalCoordData k Ω Ξ) [Fintype Ξ] (hD : D.IsTerminalData F) (fr : TerminalFrame D)
    (hfr : fr.IsTerminalFrame F) {w : Fin D.algebroid.ρ → Ω} (hw : ∀ m, w m ∈ residueCoordAlgClosure F) (hw0 : w ≠ 0) :
    (0 : EReal) ≤ derivationOrder (D.algebroid.anchor (w ᵥ* fr.scaledFrameMatrix F)) := by
  have := hD.tauSeminorm_le_anchorOrder _ (vecMul_frame_ne_zero D fr hfr hw0)
  rw [tau_vecMul_frame_eq_zero hStd D hD fr hfr hw hw0] at this
  exact this

theorem exists_nu_twistFormApply_eq_zero {A : AlgebroidData k Ω} {M : AlgebroidModule A} (T : TurrittinDecomp M) (X : Fin A.ρ → Ω) (h : T.minTwistFormVal X = 0) :
    ∃ a, addVal (T.twistFormApply a X) = 0 := by
  rcases isEmpty_or_nonempty (Fin T.numPieces) with hι | hι
  · simp [TurrittinDecomp.minTwistFormVal, iInf_of_empty] at h
  · obtain ⟨a0, ha0⟩ := Finite.exists_min (fun a => addVal (T.twistFormApply a X))
    refine ⟨a0, ?_⟩
    have e : T.minTwistFormVal X = addVal (T.twistFormApply a0 X) := le_antisymm (iInf_le _ a0) (le_iInf ha0)
    rw [← e, h]

theorem isIntegralMatrix_sum_smul (hk1 : ∀ c ∈ residueCoordAlgClosure F, c ≠ 0 → ‖c‖ = 1) {n : Type} {ρ : ℕ} {w : Fin ρ → Ω}
    (hw : ∀ m, w m ∈ residueCoordAlgClosure F) {H : Fin ρ → Matrix n n Ω} (hH : ∀ m, Statement.IsIntegralMatrix (H m)) : Statement.IsIntegralMatrix (∑ m, w m • H m) :=
  fun i j => by
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun m _ => ?_
    rw [norm_mul]; exact mul_le_one₀ (norm_le_one_of_mem_residueCoordAlgClosure hk1 (hw m)) (norm_nonneg _) (hH m i j)

theorem not_isNilpotent_residue_terminal {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
    [Algebra k E] {S : Curves.LocalToGlobal.StrictHenselianSetting k Ω E} [Fintype Ξ] (TS : TerminalSettingData S Ξ) (hTS : TS.IsTerminalSettingData)
    {w : Fin TS.ρ → Ω} (hw : ∀ m, w m ∈ residueCoordAlgClosure S.frame) (hw0 : w ≠ 0)
    (hφ0 : (0 : EReal) < derivationOrderOn (frameFieldAlgClosure S.frame) (fun h => TS.toCoordData.algebroid.anchor (w ᵥ* TS.frame.scaledFrameMatrix S.frame) h))
    (hab : ∀ i, (0 : EReal) < addVal (TS.toCoordData.algebroid.boundaryCoeffApply (w ᵥ* TS.frame.scaledFrameMatrix S.frame) i)) :
    ¬ IsNilpotent ((∑ m, w m • TS.adaptedConnMatrix₁ m).map (residueInKappa S.frame)) ∨
      ¬ IsNilpotent ((∑ m, w m • TS.adaptedConnMatrix₂ m).map (residueInKappa S.frame)) := by
  have hStd : IsStandardFramedSetup S.residueField S.frame := hTS.isStdG.toIsStandardRings.frame_standard
  have hk1 : ∀ c ∈ residueCoordAlgClosure S.frame, c ≠ 0 → ‖c‖ = 1 := isTrivialNormOn_residueCoordAlgClosure hStd.2
  have hk2 : ∀ a : Ω, ‖a‖ ≤ 1 → ∃ c ∈ residueCoordAlgClosure S.frame, ‖a - c‖ < 1 := fun a ha =>
    exists_residueCoordAlgClosure_near hStd.1.2.2 hStd.2 ha
  set X := w ᵥ* TS.frame.scaledFrameMatrix S.frame with hX
  have hD := hTS.isTerminalData
  have hfr := hTS.isTerminalFrame
  have hτ : TS.toCoordData.tauSeminorm S.frame X = 0 := tau_vecMul_frame_eq_zero hStd TS.toCoordData hD TS.frame hfr hw hw0
  have hφ : (0 : EReal) ≤ derivationOrder (TS.toCoordData.algebroid.anchor X) := phi_vecMul_frame_nonneg hStd TS.toCoordData hD TS.frame hfr hw hw0
  have hstrict := nu_lt_nu_apply_of_phi hStd _ hφ hφ0

  have hhor : (0 : EReal) < TS.toCoordData.algebroid.horizontalOrder S.frame X := by
    unfold AlgebroidData.horizontalOrder
    refine lt_min hφ0 ?_
    rcases isEmpty_or_nonempty (Fin TS.toCoordData.algebroid.numBoundary) with hι | hι
    · simp [iInf_of_empty]
    · obtain ⟨i0, hi0⟩ := Finite.exists_min (fun i => addVal (TS.toCoordData.algebroid.boundaryCoeffApply X i))
      have e : ⨅ i, addVal (TS.toCoordData.algebroid.boundaryCoeffApply X i) = addVal (TS.toCoordData.algebroid.boundaryCoeffApply X i0) := le_antisymm (iInf_le _ i0) (le_iInf hi0)
      rw [e]; exact hab i0
  have hmin : min (TS.toCoordData.decomp₁.minTwistFormVal X) (TS.toCoordData.decomp₂.minTwistFormVal X) = 0 := by
    have h1 : TerminalCoordData.tauSeminorm TS.toCoordData S.frame X = min (TS.toCoordData.algebroid.horizontalOrder S.frame X) (min (TS.toCoordData.decomp₁.minTwistFormVal X) (TS.toCoordData.decomp₂.minTwistFormVal X)) := rfl
    rw [hτ] at h1
    rcases min_choice (TS.toCoordData.algebroid.horizontalOrder S.frame X) (min (TS.toCoordData.decomp₁.minTwistFormVal X) (TS.toCoordData.decomp₂.minTwistFormVal X)) with h | h
    · rw [h] at h1; exact absurd h1.symm (ne_of_gt hhor)
    · rw [h] at h1; exact h1.symm
  have hP : ∀ {q : ℕ} (lam : Fin q → ℝ), (∀ i, lam i ∈ divisibleValueGroup S.residueField) → IsUnit (monomialDiagonal S.frame lam).det := by
    intro q lam hlam
    rw [monomialDiagonal, Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    exact fun i _ => hStd.2.valuePow_ne_zero _ (hlam i)
  have hH1 : ∑ m, w m • TS.adaptedConnMatrix₁ m = Statement.gaugeTransform (TS.toCoordData.algebroid.anchor X) (TS.toCoordData.module₁.connMatrixAt X) (monomialDiagonal S.frame TS.adaptedExponent₁) := by
    exact sum_smul_gauge_eq_gauge_vecMul TS.toCoordData.module₁ w (TS.frame.scaledFrameMatrix S.frame) (monomialDiagonal S.frame TS.adaptedExponent₁)
  have hH2 : ∑ m, w m • TS.adaptedConnMatrix₂ m = Statement.gaugeTransform (TS.toCoordData.algebroid.anchor X) (TS.toCoordData.module₂.connMatrixAt X) (monomialDiagonal S.frame TS.adaptedExponent₂) := by
    exact sum_smul_gauge_eq_gauge_vecMul TS.toCoordData.module₂ w (TS.frame.scaledFrameMatrix S.frame) (monomialDiagonal S.frame TS.adaptedExponent₂)
  rcases min_choice (TS.toCoordData.decomp₁.minTwistFormVal X) (TS.toCoordData.decomp₂.minTwistFormVal X) with h | h
  · rw [h] at hmin
    obtain ⟨a, ha⟩ := exists_nu_twistFormApply_eq_zero TS.toCoordData.decomp₁ X hmin
    left
    rw [hH1]
    refine not_isNilpotent_residue_gauge hStd hk1 hk2 TS.toCoordData.decomp₁ hD.decomp₁_isTurrittin X _ (hP _ hTS.adaptedExponent₁_mem_divisibleValueGroup) ?_ hstrict a ha
    rw [← hH1]; exact isIntegralMatrix_sum_smul hk1 hw hTS.adaptedConnMatrix₁_integral
  · rw [h] at hmin
    obtain ⟨a, ha⟩ := exists_nu_twistFormApply_eq_zero TS.toCoordData.decomp₂ X hmin
    right
    rw [hH2]
    refine not_isNilpotent_residue_gauge hStd hk1 hk2 TS.toCoordData.decomp₂ hD.decomp₂_isTurrittin X _ (hP _ hTS.adaptedExponent₂_mem_divisibleValueGroup) ?_ hstrict a ha
    rw [← hH2]; exact isIntegralMatrix_sum_smul hk1 hw hTS.adaptedConnMatrix₂_integral

theorem logDeriv_xpow_add (hF : F.IsMonomialFrame) (D : Derivation k Ω Ω) {γ δ : ℝ} (hγ : γ ∈ divisibleValueGroup K) (hδ : δ ∈ divisibleValueGroup K) :
    D (F.valuePow (γ + δ)) / F.valuePow (γ + δ) = D (F.valuePow γ) / F.valuePow γ + D (F.valuePow δ) / F.valuePow δ := by
  have h1 := hF.valuePow_ne_zero γ hγ
  have h2 := hF.valuePow_ne_zero δ hδ
  rw [hF.valuePow_add γ hγ δ hδ, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem norm_logDeriv_xpow_lt_one_of_mem_lat (hStd : IsStandardFramedSetup K F) (D : Derivation k Ω Ω) (c : BaseChart F) (hc : c.IsBaseChart)
    (hsm : ∀ i, ‖D (F.valuePow (c.exponent i)) / F.valuePow (c.exponent i)‖ < 1) :
    ∀ γ ∈ c.lattice, γ ∈ divisibleValueGroup K ∧ ‖D (F.valuePow γ) / F.valuePow γ‖ < 1 := by
  have hF := hStd.2
  intro γ hγ
  induction hγ using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨hc.exponent_mem i, hsm i⟩
  | zero =>
    refine ⟨Submodule.zero_mem _, ?_⟩
    have h0 : F.valuePow 0 = 1 := by
      have := hF.valuePow_add 0 (Submodule.zero_mem _) 0 (Submodule.zero_mem _)
      rw [add_zero] at this
      have hne := hF.valuePow_ne_zero 0 (Submodule.zero_mem _)
      exact (mul_eq_left₀ hne).1 this.symm
    rw [h0, Derivation.map_one_eq_zero, zero_div, norm_zero]; exact one_pos
  | add x y _ _ hx hy =>
    refine ⟨Submodule.add_mem _ hx.1 hy.1, ?_⟩
    rw [logDeriv_xpow_add hF D hx.1 hy.1]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hx.2 hy.2)
  | neg x _ hx =>
    refine ⟨Submodule.neg_mem _ hx.1, ?_⟩
    have e := logDeriv_xpow_add hF D hx.1 (Submodule.neg_mem _ hx.1)
    rw [add_neg_cancel] at e
    have h0 : F.valuePow 0 = 1 := by
      have := hF.valuePow_add 0 (Submodule.zero_mem _) 0 (Submodule.zero_mem _)
      rw [add_zero] at this
      have hne := hF.valuePow_ne_zero 0 (Submodule.zero_mem _)
      exact (mul_eq_left₀ hne).1 this.symm
    rw [h0, Derivation.map_one_eq_zero, zero_div] at e
    have : D (F.valuePow (-x)) / F.valuePow (-x) = -(D (F.valuePow x) / F.valuePow x) := by linear_combination (-1 : Ω) * e
    rw [this, norm_neg]; exact hx.2

theorem derivationOrderOn_pos_of_small_logDeriv (hStd : IsStandardFramedSetup K F) (D : Derivation k Ω Ω) (c : BaseChart F) (hc : c.IsBaseChart)
    (hsm : ∀ i, ‖D (F.valuePow (c.exponent i)) / F.valuePow (c.exponent i)‖ < 1) (hb : ∀ q, ‖D (F.residueCoord q)‖ < 1) :
    (0 : EReal) < derivationOrderOn (frameFieldAlgClosure F) (fun h => D h) := by
  have hF := hStd.2
  have : CharZero k := hStd.1.1
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  obtain ⟨-, -, -, -, -, -, -, -, -, hD1, -, -, -, -, -, -, -, hL7, -, -, hL8, -, -, hL10, -, -, -, hL14, hL15,
    -, -, -, -, -, -, -, hB, -⟩ := allStatements_of_std K F hStd
  rw [Foliation.Curves.Local.ThickTowers.derivationOrderOn_frameFieldAlgClosure_eq_min hStd.1.2.2 hF hD1 hB hL7 hL8 hL10 hL14 hL15 D]
  refine lt_min ?_ ?_
  · rcases isEmpty_or_nonempty (Fin F.valueRank) with hι | hι
    · simp [iInf_of_empty]
    · obtain ⟨l0, hl0⟩ := Finite.exists_min (fun l => addVal (D (F.valueCoord l) / F.valueCoord l))
      have e : ⨅ l, addVal (D (F.valueCoord l) / F.valueCoord l) = addVal (D (F.valueCoord l0) / F.valueCoord l0) := le_antisymm (iInf_le _ l0) (le_iInf hl0)
      rw [e, ← norm_lt_one_iff_nu]
      have h := (norm_logDeriv_xpow_lt_one_of_mem_lat hStd D c hc hsm (addValReal (F.valueCoord l0)) (hc.addValReal_valueCoord_mem_lattice l0)).2
      rwa [hF.valuePow_valueCoord l0] at h
  · rcases isEmpty_or_nonempty (Fin F.residueTrdeg) with hι | hι
    · simp [iInf_of_empty]
    · obtain ⟨q0, hq0⟩ := Finite.exists_min (fun q => addVal (D (F.residueCoord q)))
      have e : ⨅ q, addVal (D (F.residueCoord q)) = addVal (D (F.residueCoord q0)) := le_antisymm (iInf_le _ q0) (le_iInf hq0)
      rw [e, ← norm_lt_one_iff_nu]; exact hb q0

end Foliation.AllRanks.Local.TerminalCase
