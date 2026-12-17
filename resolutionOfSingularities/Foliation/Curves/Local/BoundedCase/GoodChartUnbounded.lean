import Foliation.Curves.Local.BoundedCase.InputStatements
import Foliation.Curves.Local.Derivations.HenselianSubringsOfUnitBall

universe u

namespace Foliation.Curves.Local.BoundedCase

open Derivations ThickTowers

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem exists_mem_divisibleValueGroup_gt (hS : IsCompletedAlgClosureSetup K) (B : ℝ) : ∃ M ∈ divisibleValueGroup K, B < M := by
  obtain ⟨a, haK, ha0, ha1⟩ := hS.exists_norm_ne_one
  have hv : addValReal a ≠ 0 := by
    simp only [addValReal, neg_ne_zero]
    intro h
    rcases Real.log_eq_zero.mp h with h | h | h
    · exact ha0 (norm_eq_zero.mp h)
    · exact ha1 h
    · linarith [norm_nonneg a]
  have hmem : addValReal a ∈ divisibleValueGroup K := Submodule.subset_span ⟨a, ⟨haK, ha0⟩, rfl⟩
  have habs : |addValReal a| ∈ divisibleValueGroup K := by
    rcases abs_choice (addValReal a) with h | h <;> rw [h]
    · exact hmem
    · exact (divisibleValueGroup K).neg_mem hmem
  have hpos : 0 < |addValReal a| := abs_pos.mpr hv
  obtain ⟨N, hN⟩ := Archimedean.arch B hpos
  refine ⟨(N + 1) • |addValReal a|, nsmul_mem habs (N + 1), ?_⟩
  rw [succ_nsmul]
  linarith

theorem exists_nu_sub_gt_of_maxThick {T : BlockTower Ω} (hT : T.IsMaximalThick F) {w : Ω} (hw : w ∈ K) (M : ℝ) :
    ∃ a ∈ T.stageField F T.numBlocks, (M : EReal) < addVal (w - a) := by
  have h := hT.2.2 w hw
  unfold breadth at h
  have hlt : (M : EReal) < ⨆ a : T.stageField F T.numBlocks, addVal (w - (a : Ω)) := by rw [h]; exact EReal.coe_lt_top M
  obtain ⟨a, ha⟩ := lt_iSup_iff.mp hlt
  exact ⟨a, a.2, ha⟩

theorem exists_maxThick_tower (h15 : MaxThickTowerDerivationStructure K F) : ∃ T : BlockTower Ω, T.IsMaximalThick F ∧ ∀ p, T.elemAt p ∈ K := by
  let T0 : BlockTower Ω := ⟨0, fun j => j.elim0, fun j => j.elim0⟩
  obtain ⟨T', hmax, -, -, hnew⟩ := h15.1 T0 (fun j => j.elim0) (fun p => p.1.elim0)
  exact ⟨T', hmax, fun p => (hnew p.1 (Nat.zero_le _)).2 p.2⟩

theorem good_of_apply_unit {T : BlockTower Ω} (hT : T.IsBlockTower F) (h7 : ChartRingsRegularHenselisation K F) {c : TowerChart F T}
    (hc : c.IsTowerChart) {θ : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)} (s : T.stageField F T.numBlocks)
    (hs : (s : Ω) ∈ c.stageRing T.numBlocks) (h0 : ((θ s : T.stageField F T.numBlocks) : Ω) ≠ 0)
    (h1 : ((θ s : T.stageField F T.numBlocks) : Ω) ∈ c.stageRing T.numBlocks) (h2 : ((θ s : T.stageField F T.numBlocks) : Ω)⁻¹ ∈ c.stageRing T.numBlocks) :
    c.IsGoodDerivation θ := by
  left
  refine ⟨s, hs, ?_⟩
  have hO := ((h7 T hT c hc).2 T.numBlocks le_rfl).1
  have n1 : ‖((θ s : T.stageField F T.numBlocks) : Ω)‖ ≤ 1 := (hO h1).2
  have n2 : ‖((θ s : T.stageField F T.numBlocks) : Ω)⁻¹‖ ≤ 1 := (hO h2).2
  rw [norm_inv] at n2
  have hpos : 0 < ‖((θ s : T.stageField F T.numBlocks) : Ω)‖ := norm_pos_iff.mpr h0
  intro hlt
  have : 1 < ‖((θ s : T.stageField F T.numBlocks) : Ω)‖⁻¹ := (one_lt_inv₀ hpos).mpr hlt
  linarith

theorem req_top_eq_of_gammaOnlyAtLevelZero {T' : BlockTower Ω} (Q : ℝ → RequirementRules T') (hQ : ∀ γ, (Q γ).IsAdmissible F)
    (hg : GammaOnlyAtLevelZero Q) (hJ : 1 ≤ T'.numBlocks) (γ : ℝ) (d d' : T'.Index → Ω × ℝ) :
    (Q γ).required T'.numBlocks d = (Q 0).required T'.numBlocks d' := by
  rw [(hg γ 0 T'.numBlocks hJ).1]
  exact ((hQ 0).1 T'.numBlocks).1 d d' (fun p hp => absurd p.1.isLt (not_lt.mpr hp))

theorem eta_ne_top_of_thick {T : BlockTower Ω} (hT : T.IsThick F) (c : TowerChart F T) : c.totalGap ≠ ⊤ := by
  unfold TowerChart.totalGap
  refine Finset.sum_induction _ (fun x => x ≠ ⊤) (fun a b ha hb => (EReal.add_lt_top ha hb).ne)
    EReal.zero_ne_top (fun p _ => ?_)
  rw [sub_eq_add_neg, ← EReal.coe_neg]
  exact (EReal.add_lt_top (hT p) (EReal.coe_ne_top _)).ne

def toLowerLevelRequirements (S : NormalModule.DenseBlockData F) (Q : RequirementRules S.tower) : S.LowerLevelRequirements :=
  ⟨Q.required, Q.latticeExponents, Q.maxIdealExponents, Q.residueConstants, fun b _ => {db | IsBlockData K (S.tower.stageField F b) (S.tower.generator b) db}⟩

theorem toLowerLevelRequirements_valid (hF : F.IsMonomialFrame) (hr : 0 < F.valueRank) (S : NormalModule.DenseBlockData F) {Q : RequirementRules S.tower}
    (hQ : Q.IsAdmissible F) : (toLowerLevelRequirements S Q).IsValid :=
  ⟨hQ.1, hQ.2.1, hQ.2.2.1, hQ.2.2.2.1, hQ.2.2.2.2, fun _ _ _ _ => rfl, fun _ _ _ hdb => hdb,
    fun _ _ g0 rho0 hg0 => by
      obtain ⟨db, h1, h2⟩ := exists_fine_blockData hF hr _ _ g0 rho0 hg0
      exact ⟨db, h1, h2⟩⟩

theorem meets_of_toLowerLevelRequirements_met {S : NormalModule.DenseBlockData F} {Q : RequirementRules S.tower} {c : TowerChart F S.tower} (h : (toLowerLevelRequirements S Q).IsMetBy c) :
    Q.Meets c := h.2

theorem goodChartExists_of_not_isBoundedDerivation (hstd : IsStandardFramedSetup K F) (D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)) (hD : RestrictsToNonzeroDerivation K D)
    (hU : ¬ IsBoundedDerivation D) (hD1 : ValueGroupAndRankBounds K F) (h14 : ChartDerivationsMonomialAndBounded K F) (h15 : MaxThickTowerDerivationStructure K F)
    (hD2 : IntegralTranscendenceBasisExists K F) (hL1 : ∀ S : NormalModule.DenseBlockData F, S.IsStandard → 0 < S.trdeg → S.IsInfiniteBreadthBlock)
    (hL1z : TopFieldEqOfNoDenseBlock K F) (hD3 : MaxThickChartExists K F) (hD5 : CoeffValuationBoundExists K F)
    (hP1 : ∀ S : NormalModule.DenseBlockData F, S.IsStandard → ∀ C, S.UnboundedCaseGoodChartExists C) :
    GoodChartExists K F D := by
  obtain ⟨T, hTm, hTK⟩ := exists_maxThick_tower h15
  obtain ⟨n, z, hzK, hzO, hzi, hzs⟩ := hD2 hstd T hTm hTK
  obtain ⟨Rf, hRf⟩ := hD3 hstd T hTm
  let S : NormalModule.DenseBlockData F := ⟨D, T, n, z, Rf⟩
  have hS : S.IsStandard := ⟨hstd, hD.apply_mem, hD.exists_apply_ne_zero, hTm, hTK, hzK, hzi, hzs, hRf⟩
  rcases Nat.eq_zero_or_pos n with hn | hn
  ·
    exfalso
    have htop : T.stageField F T.numBlocks = algClosureInCompletion K := hL1z S hS hn
    apply hU
    have hb := h14.2.2 T hTm.1 hTm.2.1 (restrictDerivation htop.le D)
    unfold IsBoundedDerivation
    have e := derivationOrderOn_congr htop (f := fun h => restrictDerivation htop.le D h)
      (f' := fun a => ((D a : algClosureInCompletion K) : Ω)) (fun a => rfl)
    rwa [e] at hb
  · obtain ⟨hzb, -, htop0⟩ := hL1 S hS hn
    have htop : (T.snoc z).stageField F (T.snoc z).numBlocks = algClosureInCompletion K := htop0
    have hTw : (T.snoc z).IsBlockTower F := (T.isTower_snoc_iff z F).2 ⟨hTm.1, hzb⟩
    obtain ⟨C, hC⟩ := hD5 S hS
    have hunb : derivationOrderOn (algClosureInCompletion K) (fun a => S.derivationFn a) = ⊥ := by
      unfold IsBoundedDerivation at hU
      rw [not_lt, le_bot_iff] at hU
      rw [← hU]
      congr 1
      funext a
      classical
      simp only [NormalModule.DenseBlockData.derivationFn, derivationToFun, dif_pos a.2]
      rfl
    obtain ⟨-, e, he, -, -, hmain⟩ := hP1 S hS C hC hn hunb
    refine ⟨T, n, z, T.snoc z, ⟨hTm, hTK, hzK, fun h => absurd h hn.ne', fun _ => rfl, hTw, htop⟩, ?_⟩
    intro Q hQ hg

    let d0 : (T.snoc z).Index → Ω × ℝ := fun _ => (0, 0)
    let top := (Q 0).required (T.snoc z).numBlocks d0
    have htopO : (↑top : Set Ω) ⊆ normLeOneIn (algClosureInCompletion K) := by
      have := (hQ 0).2.1 (T.snoc z).numBlocks d0
      rwa [htop] at this
    obtain ⟨ρ0, -, hρ0⟩ := hmain hzO top htopO
    have hx : ((|e| + C + 1 : ℝ) : EReal) + Rf.totalGap ≠ ⊤ :=
      (EReal.add_lt_top (EReal.coe_ne_top _) (eta_ne_top_of_thick hTm.2.1 Rf)).ne
    obtain ⟨M, hM, hMgt⟩ := exists_mem_divisibleValueGroup_gt hstd.1.2.2
      (max ρ0 (((|e| + C + 1 : ℝ) : EReal) + Rf.totalGap).toReal)

    choose a ha hav using fun l => exists_nu_sub_gt_of_maxThick hTm (hzK l) M
    let zd : BlockData Ω n := ⟨a, fun _ => M⟩
    have hzd : S.IsValidDenseData zd := fun l => ⟨ha l, hM, hav l⟩
    let γ := e - M
    have hγ : γ ∈ divisibleValueGroup K := (divisibleValueGroup K).sub_mem he hM
    let Q' : RequirementRules T := ((Q γ).restrictTo zd).union (RequirementRules.ofLatticeExponents T {γ})
    have hQ' : Q'.IsAdmissible F := RequirementRules.union_isAdmissible (RequirementRules.restrictTo_isAdmissible _ (hQ γ) zd)
      (RequirementRules.ofLatticeExponents_isAdmissible _ (by simpa using hγ))
    have hM2 : ((|e| + C + 1 : ℝ) : EReal) + S.flatChart.totalGap < (M : EReal) :=
      lt_of_le_of_lt (EReal.le_coe_toReal hx)
        (EReal.coe_lt_coe_iff.mpr (lt_of_le_of_lt (le_max_right _ _) hMgt))
    obtain ⟨c, hadm, hmet, htopc, -, θ, hθL, hθ, hgood, -⟩ :=
      hρ0 M hM (lt_of_le_of_lt (le_max_left _ _) hMgt) hM2 zd hzd (fun _ => rfl) (toLowerLevelRequirements S Q')
        (toLowerLevelRequirements_valid hstd.2 hD1.2.2.1 S hQ')
    have hmeet := meets_of_toLowerLevelRequirements_met hmet
    refine ⟨c, hadm.isChart, γ, hγ, ?_, ?_, θ, ?_, hθL, hgood⟩
    · exact RequirementRules.ofLatticeExponents_meets (RequirementRules.meets_union_right hmeet) γ (Finset.mem_singleton_self _)
    · apply RequirementRules.meets_of_restrictTo
      · rw [hadm.lastBlockData_eq]; exact RequirementRules.meets_union_left hmeet
      · have e1 : (Q γ).required (T.numBlocks + 1) c.dataPairs = top := req_top_eq_of_gammaOnlyAtLevelZero Q hQ hg (by simp) γ _ _
        rw [e1]; exact htopc
    · intro h
      rw [hθ h, show -γ = M - e by simp only [γ]; ring]
      rfl

end Foliation.Curves.Local.BoundedCase
