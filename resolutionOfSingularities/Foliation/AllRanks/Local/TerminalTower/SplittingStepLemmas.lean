import Foliation.AllRanks.Local.TerminalTower.CyclicDataBridge

open Foliation.Curves.Local.Derivations Foliation.Curves.Local.ThickTowers Finset

universe u

namespace Foliation.AllRanks.Local.TerminalTower

noncomputable section

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {ρ : ℕ} {gam : Fin ρ → ℝ}
  {D0 : Fin ρ → Derivation k Ω Ω} {abar : Fin ρ → Fin F.valueRank → Ω} {bbar : Fin ρ → Fin F.residueTrdeg → Ω}

theorem blockMatrixComb_sub (T : BlockTower Ω) (c : (p : T.Index) → Fin (T.blockLen p.1) → Ω) (z z' : T.Index → Ω) (p : T.Index) :
    blockMatrixComb T c z p - blockMatrixComb T c z' p = blockMatrixComb T c (z - z') p := by
  unfold blockMatrixComb
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s _ => by simp only [Pi.sub_apply]; ring

theorem blockMatrixComb_mem (T : BlockTower Ω) (c : (p : T.Index) → Fin (T.blockLen p.1) → Ω) (z : T.Index → Ω) (p : T.Index)
    (M : IntermediateField k Ω) (hM : frameFieldAlgClosure F ≤ M) (hz : ∀ s, z ⟨p.1, s⟩ ∈ M)
    (hc : ∀ s, c p s ∈ residueCoordAlgClosure F) : blockMatrixComb T c z p ∈ M := by
  unfold blockMatrixComb
  exact sum_mem fun s _ => mul_mem (hM (residueCoordAlgClosure_le_frameFieldAlgClosure (hc s))) (hz s)

theorem gap_le_eta (hStd : IsStandardFramedSetup K F) {T : BlockTower Ω} (hT : T.IsMaximalThick F) (R0 : TowerChart F T)
    (hR0 : R0.IsTowerChart) {η₀ : ℝ} (hη : R0.totalGap = (η₀ : EReal)) :
    0 ≤ η₀ ∧ ∀ p : T.Index, T.breadthAt F p - (η₀ : EReal) ≤ ((R0.radius p : ℝ) : EReal) ∧
      ((R0.radius p : ℝ) : EReal) < addVal (chartRemainder R0 p) := by
  have hB := towerFieldsBasicFacts K F hStd
  have hTh := hT.2.1
  have hreal : ∀ p : T.Index, ∃ gp : ℝ, T.breadthAt F p - ((R0.radius p : ℝ) : EReal) = (gp : EReal) ∧ 0 < gp := by
    intro p
    have hρ : ((R0.radius p : ℝ) : EReal) < addVal (chartRemainder R0 p) := (hR0.isBlockData p.1 p.2).2.2
    have hle : addVal (T.elemAt p - R0.center p) ≤ T.breadthAt F p :=
      le_iSup (fun a : T.stageField F p.1 => addVal (T.elemAt p - (a : Ω))) ⟨R0.center p, (hB.2.2.2.2 T hT.1 R0 hR0 p).1⟩
    have hb : T.breadthAt F p = ((T.breadthAt F p).toReal : EReal) :=
      (EReal.coe_toReal (hTh p) (br_ne_bot_at_zero _ _)).symm
    have h3 : ((R0.radius p : ℝ) : EReal) < T.breadthAt F p := lt_of_lt_of_le hρ hle
    refine ⟨(T.breadthAt F p).toReal - R0.radius p, by rw [EReal.coe_sub, ← hb], ?_⟩
    rw [hb, EReal.coe_lt_coe_iff] at h3; linarith
  choose gp hgp hgp0 using hreal
  have hsum : η₀ = ∑ p, gp p := by
    have h : R0.totalGap = ((∑ p, gp p : ℝ) : EReal) := by
      rw [TowerChart.totalGap, ereal_coe_finset_sum]; exact Finset.sum_congr rfl fun p _ => hgp p
    rw [hη] at h; exact_mod_cast h
  refine ⟨hsum ▸ Finset.sum_nonneg fun p _ => (hgp0 p).le, fun p => ⟨?_, (hR0.isBlockData p.1 p.2).2.2⟩⟩
  have hle : gp p ≤ ∑ p, gp p :=
    Finset.single_le_sum (f := gp) (fun q _ => (hgp0 q).le) (Finset.mem_univ p)
  have hb : T.breadthAt F p = ((R0.radius p : ℝ) : EReal) + (gp p : EReal) := by
    rw [← hgp p, add_comm, EReal.sub_add_cancel]
  rw [hb, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  linarith

theorem residual_estimates (hStd : IsStandardFramedSetup K F) (hO : DifferentialFormFacts K F) (A : TerminalTowerSystem F ρ gam D0 abar bbar) (i : Fin ρ)
    (R0 : TowerChart F A.tower) (hR0 : R0.IsTowerChart) {η₀ μ ε : ℝ}
    (hη : R0.totalGap = (η₀ : EReal)) (hηε : η₀ < ε)
    (hgap : ∀ p, A.tower.breadthAt F p - (η₀ : EReal) ≤ ((R0.radius p : ℝ) : EReal))
    (E : Derivation k Ω Ω) (hE : E ∈ Curves.Local.Derivations.boundedDerivations k Ω) (hEL : ∀ a ∈ frameFieldAlgClosure F, E a ∈ frameFieldAlgClosure F)
    (hEtop : ∀ a ∈ A.topField, E a ∈ A.topField)
    (hH : A.LieNextCondition i E (fun _ => μ) (fun _ => ε)) :
    ∀ p : A.tower.Index, ∃ hr : A.residual R0 i E p ∈ A.topField,
      A.tower.breadthAt F p + ((μ : ℝ) : EReal) ≤ differentialVal (A.tower.stageField F p.1) (boundedDifferential (A.tower.stageField F p.1) (A.residual R0 i E p)) ∧
      ∀ p' : A.tower.Index, p.1.val ≤ p'.1.val →
        A.tower.breadthAt F p + ((μ - η₀ : ℝ) : EReal) ≤
          addVal ((R0.basisDerivation (.inr (.inr p')) ⟨A.residual R0 i E p, hr⟩ : A.topField) : Ω) := by
  intro p
  have hB := towerFieldsBasicFacts K F hStd
  have hTT : A.tower.IsBlockTower F := A.maxThick.1
  set M := A.tower.stageField F p.1 with hMdef
  have hL0M : frameFieldAlgClosure F ≤ M := A.tower.L_mono F (Nat.zero_le _)
  have haM : ∀ q : A.tower.Index, R0.center q ∈ A.tower.stageField F q.1 := fun q => (hB.2.2.2.2 A.tower hTT R0 hR0 q).1
  have hy0top : ∀ q : A.tower.Index, chartRemainder R0 q ∈ A.topField := fun q =>
    sub_mem (A.tower.L_mono F (Nat.succ_le_of_lt q.1.isLt) (A.tower.y_mem_L_succ F q.1 q.2))
      (A.tower.L_mono F q.1.isLt.le (haM q))
  have hc : ∀ s, A.coeff i p s ∈ residueCoordAlgClosure F := fun s => A.coeff_mem_residueCoordAlgClosure i p s
  have hr : A.residual R0 i E p ∈ A.topField :=
    sub_mem (hEtop _ (hy0top p)) (blockMatrixComb_mem A.tower (A.coeff i) (chartRemainder R0) p A.topField
      (A.tower.L_mono F (Nat.zero_le _)) (fun s => hy0top _) hc)
  refine ⟨hr, ?_⟩

  have hmem : IsThickTowerMember F (frameFieldAlgClosure F) := ⟨A.tower, hTT, A.maxThick.2.1, 0, Nat.zero_le _, rfl⟩
  have h1 : boundedDifferential (frameFieldAlgClosure F) (chartRemainder R0 p) - boundedDifferential (frameFieldAlgClosure F) (A.tower.elemAt p) ∈ spanDifferentials (frameFieldAlgClosure F) M := by
    have e : boundedDifferential (frameFieldAlgClosure F) (chartRemainder R0 p) - boundedDifferential (frameFieldAlgClosure F) (A.tower.elemAt p) = -(boundedDifferential (frameFieldAlgClosure F) (R0.center p)) := by
      rw [chartRemainder, boundedDifferential_map_sub']; abel
    rw [e]
    exact neg_mem (Submodule.subset_span ⟨R0.center p, haM p, rfl⟩)
  have hbfin : A.tower.breadthAt F p = (((A.tower.breadthAt F p).toReal : ℝ) : EReal) :=
    (EReal.coe_toReal (A.maxThick.2.1 p) (br_ne_bot_at_zero _ _)).symm
  set β := (A.tower.breadthAt F p).toReal with hβ
  have h2 : A.tower.breadthAt F p - ((ε : ℝ) : EReal) < differentialVal (frameFieldAlgClosure F) (boundedDifferential (frameFieldAlgClosure F) (chartRemainder R0 p)) := by
    rw [hO.differentialVal_boundedDifferential_eq_breadth _ hmem]
    have hρ : ((R0.radius p : ℝ) : EReal) < addVal (chartRemainder R0 p) := (hR0.isBlockData p.1 p.2).2.2
    calc A.tower.breadthAt F p - ((ε : ℝ) : EReal) = ((β - ε : ℝ) : EReal) := by rw [hbfin, EReal.coe_sub]
      _ < ((β - η₀ : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr (by linarith)
      _ = A.tower.breadthAt F p - (η₀ : EReal) := by rw [hbfin, EReal.coe_sub]
      _ ≤ ((R0.radius p : ℝ) : EReal) := hgap p
      _ < addVal (chartRemainder R0 p) := hρ
      _ ≤ breadth (frameFieldAlgClosure F) (chartRemainder R0 p) := nu_le_br_at_zero _ _

  have h3 := hH p (boundedDifferential (frameFieldAlgClosure F) (chartRemainder R0 p)) h1 h2

  have e1 : lieDerivative (frameFieldAlgClosure F) E (boundedDifferential (frameFieldAlgClosure F) (chartRemainder R0 p)) = boundedDifferential (frameFieldAlgClosure F) (E (chartRemainder R0 p)) := lieDerivative_boundedDifferential hE hEL _
  have e2 : restrictForm (frameFieldAlgClosure F) M (boundedDifferential (frameFieldAlgClosure F) (E (chartRemainder R0 p))) = boundedDifferential M (E (chartRemainder R0 p)) := restrictForm_boundedDifferential hL0M _
  have e3 : boundedDifferential M (blockMatrixComb A.tower (A.coeff i) A.tower.elemAt p) = boundedDifferential M (blockMatrixComb A.tower (A.coeff i) (chartRemainder R0) p) := by
    have hdiff : blockMatrixComb A.tower (A.coeff i) A.tower.elemAt p - blockMatrixComb A.tower (A.coeff i) (chartRemainder R0) p ∈ M := by
      rw [blockMatrixComb_sub]
      have : A.tower.elemAt - chartRemainder R0 = R0.center := by funext q; simp [chartRemainder]
      rw [this]
      exact blockMatrixComb_mem A.tower (A.coeff i) R0.center p M hL0M (fun s => haM ⟨p.1, s⟩) hc
    have := boundedDifferential_eq_zero_of_mem (L := M) hdiff
    rw [boundedDifferential_map_sub', sub_eq_zero] at this
    exact this
  have hiii : A.tower.breadthAt F p + ((μ : ℝ) : EReal) ≤ differentialVal M (boundedDifferential M (A.residual R0 i E p)) := by
    rw [e1, e2, e3, ← boundedDifferential_map_sub'] at h3
    exact h3
  refine ⟨hiii, ?_⟩

  intro p' hp'
  obtain ⟨θ, hθ, -, -, -, hv⟩ := hO.thickTowerDerivation_dualBasis A.tower A.maxThick R0 hR0 p.1 p.1.isLt.le
  have hv2 := (hv (boundedDifferential M (A.residual R0 i E p))).2
  rw [hη] at hv2
  have hinf : (⨅ q, addVal ((boundedDifferential M (A.residual R0 i E p)) (θ q))) ≤
      addVal ((R0.basisDerivation (.inr (.inr p')) ⟨A.residual R0 i E p, hr⟩ : A.topField) : Ω) := by
    refine (iInf_le _ ⟨p', hp'⟩).trans (le_of_eq ?_)
    show addVal ((θ ⟨p', hp'⟩ : Derivation k Ω Ω) (A.residual R0 i E p)) = _
    have := hθ ⟨p', hp'⟩ ⟨A.residual R0 i E p, hr⟩
    rw [← this]
  have hfin := hiii.trans (hv2.trans (add_le_add hinf le_rfl))
  rw [hbfin, ← EReal.coe_add] at hfin
  have := coe_sub_le_of_coe_le_add_coe hfin
  rw [hbfin, ← EReal.coe_add]
  refine le_trans (le_of_eq ?_) this
  congr 1; ring

theorem lieNextBound_congr {L : IntermediateField k Ω} {E : Derivation k Ω Ω} {C : CyclicBlockData Ω}
    {μ μ' ε ε' : ℕ → ℝ} {m : ℕ} (hμ : ∀ l < m, μ l = μ' l) (hε : ∀ l < m, ε l = ε' l) :
    LieNextBound F L E C μ ε m → LieNextBound F L E C μ' ε' m := by
  intro H l hl; rw [← hμ l hl, ← hε l hl]; exact H l hl

theorem lieNextCondition_mono (A : TerminalTowerSystem F ρ gam D0 abar bbar) (i : Fin ρ) {E : Derivation k Ω Ω}
    {μf εf : Fin A.tower.numBlocks → ℝ} {μ ε : ℝ} (H : A.LieNextCondition i E μf εf) (hμ : ∀ b, μ ≤ μf b)
    (hε : ∀ b, ε ≤ εf b) : A.LieNextCondition i E (fun _ => μ) (fun _ => ε) := by
  intro p ω h1 h2
  have h2' : A.tower.breadthAt F p - ((εf p.1 : ℝ) : EReal) < differentialVal (frameFieldAlgClosure F) ω :=
    lt_of_le_of_lt (EReal.sub_le_sub le_rfl (EReal.coe_le_coe_iff.mpr (hε p.1))) h2
  refine le_trans ?_ (H p ω h1 h2')
  exact add_le_add le_rfl (EReal.coe_le_coe_iff.mpr (by linarith [hμ p.1]))

end

end Foliation.AllRanks.Local.TerminalTower
