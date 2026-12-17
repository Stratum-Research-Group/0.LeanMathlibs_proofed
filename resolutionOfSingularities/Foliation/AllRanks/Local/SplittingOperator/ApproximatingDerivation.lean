import Foliation.AllRanks.Local.Statement.ConnectionMatrices
import Foliation.Curves.Local.Derivations.LocalTheoryComplete

universe u

namespace Foliation.AllRanks.Local.SplittingOperator

open Curves.Local.Derivations Statement

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem derivation_sum_apply {A M : Type*} [CommRing A] [Algebra k A] [AddCommGroup M] [Module A M] [Module k M]
    {ι : Type*} (s : Finset ι) (f : ι → Derivation k A M) (a : A) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  show (Derivation.coeFnAddMonoidHom (∑ i ∈ s, f i)) a = _
  rw [map_sum, Finset.sum_apply]; rfl

theorem exists_norm_bound_of_bdd {θ : Derivation k Ω Ω} (hθ : IsBoundedDerivation θ) :
    ∃ m : ℝ, ∀ h : Ω, ‖θ h‖ ≤ Real.exp (-m) * ‖h‖ := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, (m : EReal) ≤ derivationOrder θ := by
    unfold IsBoundedDerivation at hθ
    induction h : derivationOrder θ using EReal.rec with
    | bot => rw [h] at hθ; exact absurd hθ (lt_irrefl _)
    | coe x => exact ⟨x, le_rfl⟩
    | top => exact ⟨0, le_top⟩
  refine ⟨m, fun h => ?_⟩
  by_cases h0 : h = 0
  · simp [h0]
  have hle : derivationOrder θ ≤ addVal (θ h) - addVal h := by
    unfold derivationOrder
    exact (iInf_le _ h).trans (iInf_le _ h0)
  have h1 : ((m + addValReal h : ℝ) : EReal) ≤ addVal (θ h) := by
    have := hm.trans hle
    rw [nu_of_ne h0] at this
    rw [EReal.coe_add]
    exact (EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))).1 this
  rw [coe_le_nu_iff'] at h1
  have hp : 0 < ‖h‖ := norm_pos_iff.2 h0
  calc ‖θ h‖ ≤ Real.exp (-(m + addValReal h)) := h1
    _ = Real.exp (-m) * ‖h‖ := by
      rw [addValReal, neg_add, neg_neg, Real.exp_add, Real.exp_log hp]

theorem exists_derivation_approx_topField {K : IntermediateField k Ω} {F : MonomialFrame K} (hStd : IsStandardFramedSetup K F) {T : BlockTower Ω}
    (hT : T.IsMaximalThick F) {D : Derivation k Ω Ω} (hD : D ∈ boundedDerivations k Ω) (M : ℝ) :
    ∃ Dsh : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks),
      ((M : ℝ) : EReal) ≤ derivationOrderOn (T.stageField F T.numBlocks) (fun h => D h - (Dsh h : Ω)) := by
  classical
  haveI : CharZero k := hStd.1.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hL1, -, -, -, -, -, -, hL7, -, -, -, hD8, -, hL10, -, -, -, -,
    hL15, -⟩ := allStatements_of_std K F hStd
  have hTw : T.IsBlockTower F := hT.1

  obtain ⟨c, hc, -, -⟩ := hD8 T hTw hT.2.1 1 one_pos (fun _ _ => ∅) (fun _ _ => ∅) (fun _ _ => ∅)
    (fun _ _ => ∅) (fun _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩)
    (fun _ _ => by simp) (fun _ _ _ h => by simp at h) (fun _ _ _ h => by simp at h)
    (fun _ _ => by simp)
  set LJ := T.stageField F T.numBlocks
  have hcm : ∀ e, c.coord e ∈ LJ := fun e => TowerChart.coord_mem_towerTopField hStd hL7 hTw hc e
  obtain ⟨hB1, -⟩ := hL10 T hTw c hc
  have hbas : ∀ e, c.IsBasisDerivation e (c.basisDerivation e) := by
    intro e
    have hex : ∃ θ, c.IsBasisDerivation e θ := (hB1 e).exists
    unfold TowerChart.basisDerivation; rw [dif_pos hex]; exact hex.choose_spec

  obtain ⟨-, hdense, hext, -, -, hDDiff, -⟩ := hL15
  have hext' := (hext T hT).1
  let θ0 : (Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) → Derivation k LJ Ω :=
    fun e => (Algebra.linearMap LJ Ω).compDer (c.basisDerivation e)
  have hθ0 : ∀ e a, θ0 e a = ((c.basisDerivation e a : LJ) : Ω) := fun e a => rfl
  choose Θ hΘ using fun e => (hext' (θ0 e)).exists
  have hΘb : ∀ e, ∃ m : ℝ, ∀ h : Ω, ‖Θ e h‖ ≤ Real.exp (-m) * ‖h‖ :=
    fun e => exists_norm_bound_of_bdd ((hDDiff _).1 (hΘ e).1)
  choose mb hmb using hΘb

  let den : (Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) → Ω := fun e => if e.isLeft then c.coord e else 1
  have hden : ∀ e, den e ≠ 0 := by
    intro e
    rcases e with i | j | p
    · simp only [den, Sum.isLeft_inl, if_true, TowerChart.coord]
      exact TowerChart.xp_ne_zero c hStd.2 hc.isBaseChart i
    · simp [den]
    · simp [den]
  let ce : (Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) → Ω := fun e => D (c.coord e) / den e

  have hΘz : ∀ e e', Θ e (c.coord e') = if e = e' then den e else 0 := by
    intro e e'
    rw [show c.coord e' = ((⟨c.coord e', hcm e'⟩ : LJ) : Ω) from rfl, (hΘ e).2, hθ0,
      hbas e e' ⟨c.coord e', hcm e'⟩ rfl]

  have hDsum : ∀ a : LJ, D a = ∑ e, ce e * Θ e a := by
    let Δ : Derivation k Ω Ω := D - ∑ e, ce e • Θ e
    have hΔz : ∀ e', Δ (c.coord e') = 0 := by
      intro e'
      simp only [Δ, Derivation.sub_apply, derivation_sum_apply, Derivation.smul_apply, smul_eq_mul, hΘz,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      simp only [ce]; rw [div_mul_cancel₀ _ (hden e'), sub_self]
    let Δ' : Derivation k LJ Ω := Δ.compAlgebraMap LJ
    have hΔ' : ∀ a : LJ, Δ' a = Δ a := fun a => rfl
    have hE : IntermediateField.adjoin k (Set.range c.coord) ≤ derivationKernelField Δ' := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨e, rfl⟩
      exact ⟨hcm e, by rw [hΔ']; exact hΔz e⟩
    have hAL : relAlgClosure (IntermediateField.adjoin k (Set.range c.coord)) ≤ LJ := by
      refine le_trans (relAlgClosure_mono (TowerChart.adjoin_coord_le_towerTopField hStd hL7 hTw hc)) ?_
      rw [relAlgClosure_blockTower_field F T T.numBlocks]
    have hK := relAlgClosure_le_derivationKernelField Δ' hE hAL
    intro a
    have h0 := apply_eq_zero_of_mem_derivationKernelField (hK (TowerChart.towerTopField_le_relAlgClosure_adjoin_coord hStd hTw hc a.2))
    rw [hΔ'] at h0
    simp only [Δ, Derivation.sub_apply, derivation_sum_apply, Derivation.smul_apply, smul_eq_mul,
      sub_eq_zero] at h0
    exact h0

  have happ : ∀ e, ∃ v : LJ, ‖ce e - (v : Ω)‖ ≤ Real.exp (-M + mb e) := by
    intro e
    obtain ⟨v, hd, hv⟩ := Metric.dense_iff.1 (hdense T hT) (ce e) (Real.exp (-M + mb e))
      (Real.exp_pos _)
    refine ⟨⟨v, hv⟩, ?_⟩
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hd
    exact hd.le
  choose v hv using happ
  refine ⟨∑ e, v e • c.basisDerivation e, ?_⟩
  rw [le_derivationOrderOn_iff']
  intro h hh
  have hh' : (h : Ω) ≠ 0 := by simpa using hh
  have e1 : D h - ((∑ e, v e • c.basisDerivation e) h : Ω) = ∑ e, (ce e - v e) * Θ e h := by
    rw [hDsum h]
    have : ((∑ e, v e • c.basisDerivation e) h : Ω) = ∑ e, (v e : Ω) * Θ e h := by
      rw [derivation_sum_apply]
      simp only [Derivation.smul_apply, smul_eq_mul]
      push_cast
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [(hΘ e).2, hθ0]
    rw [this, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => by ring
  rw [e1, nu_of_ne hh', ← EReal.coe_add, coe_le_nu_iff']
  have hp : 0 < ‖(h : Ω)‖ := norm_pos_iff.2 hh'
  have hbound : Real.exp (-(M + addValReal (h : Ω))) = Real.exp (-M) * ‖(h : Ω)‖ := by
    rw [addValReal, neg_add, neg_neg, Real.exp_add, Real.exp_log hp]
  rw [hbound]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun e _ => ?_
  rw [norm_mul]
  calc ‖ce e - (v e : Ω)‖ * ‖Θ e h‖ ≤ Real.exp (-M + mb e) * (Real.exp (-mb e) * ‖(h : Ω)‖) :=
        mul_le_mul (hv e) (hmb e h) (norm_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (-M) * ‖(h : Ω)‖ := by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

end Foliation.AllRanks.Local.SplittingOperator
