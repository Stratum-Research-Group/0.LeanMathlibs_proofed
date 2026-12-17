import Foliation.AllRanks.Local.LieAlgebroid.ThickTowerUnitChart
import Foliation.CodimOne.CurvesInputs.ThickCaseExportMargin
import Foliation.Curves.Local.BoundedCase.GoodChartBoundedAlgebraicTop
namespace Foliation.AllRanks.Local.LieAlgebroid end Foliation.AllRanks.Local.LieAlgebroid

universe u

namespace Foliation.Curves.Local.BoundedCase

open Derivations
open ThickTowers
open NormalModule
open AllRanks.Local.LieAlgebroid

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

def _root_.Foliation.AllRanks.Local.LieAlgebroid.HasUnitChartsInSlopeWindow (F : MonomialFrame K) (D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)) (φ e : ℝ) (T : BlockTower Ω) : Prop :=
  ∀ Q : ℝ → RequirementRules T, (∀ γ, (Q γ).IsAdmissible F) → GammaOnlyAtLevelZero Q →
    ∃ c : TowerChart F T, c.IsTowerChart ∧ ∃ γ : ℝ, γ ∈ divisibleValueGroup K ∧ γ ∈ c.lattice ∧ φ < γ ∧ γ < φ + e ∧ (Q γ).Meets c ∧
      ∃ θ ∈ c.logDerivations, (∀ h : T.stageField F T.numBlocks, (θ h : Ω) = F.valuePow (-γ) * derivationToFun D (h : Ω)) ∧
        ∃ (p : T.Index) (s : T.stageField F T.numBlocks), (s : Ω) = c.normalizedCoord p ∧ ‖(θ s : Ω)‖ = 1

theorem _root_.Foliation.AllRanks.Local.LieAlgebroid.hasUnitChartsInSlopeWindow_of_tower_top_eq (hstd : IsStandardFramedSetup K F) {D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)} (hD : RestrictsToNonzeroDerivation K D) (hB : IsBoundedDerivation D)
    (A : AdaptedTowerData F (continuousExtension D)) (hA : IsAdaptedTower A) (htop : A.tower.stageField F A.tower.numBlocks = algClosureInCompletion K)
    (hlt : (A.φ : EReal) < derivationOrderOn (frameFieldAlgClosure F) (fun h => continuousExtension D h)) {e : ℝ} (he : 0 < e) : HasUnitChartsInSlopeWindow F D A.φ e A.tower := by
  obtain ⟨-, hagree, -⟩ := (denseCaseInputs_holds K F hstd).continuousExtensionOfBounded hstd D hD hB
  intro Q hQ hg
  let Dsh : Derivation k A.topField A.topField := scaledDerivation htop 1 (one_mem _) D
  have hphi : ((A.φ + A.τ + 1 : ℝ) : EReal) ≤ derivationOrderOn A.topField (fun h => continuousExtension D h - (Dsh h : Ω)) := by
    rw [derivationOrderOn_eq_top_of_forall_eq_zero]
    · exact le_top
    · intro h
      have hh : (h : Ω) ∈ algClosureInCompletion K := htop ▸ h.2
      rw [scaledDerivation_apply, one_mul, show (h : Ω) = ((⟨h, hh⟩ : algClosureInCompletion K) : Ω) from rfl, hagree]
      classical
      simp only [derivationToFun, dif_pos hh, sub_self]
  obtain ⟨R, hR, γ, hγ, hγL, h1, h2, hmeet, V, hV, hgood, hp⟩ := thickTower_exists_unitChart hstd A hA hlt Dsh hphi e he Q hQ hg
  exact ⟨R, hR, γ, hγ, hγL, h1, h2, hmeet, V, hgood.1, fun h => by rw [hV h, scaledDerivation_apply, one_mul], hp⟩

set_option maxHeartbeats 1000000 in
theorem _root_.Foliation.AllRanks.Local.LieAlgebroid.hasUnitChartsInSlopeWindow_snoc_of_setup (hstd : IsStandardFramedSetup K F) {D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)} (U : BoundedCaseChoices K F D) (hU : U.IsGoodSetup)
    (hs0 : U.adaptedTower.φ < U.patternStep) (hs0L : (U.patternStep : EReal) ≤ phiBaseField F D)
    (hlt : (U.adaptedTower.φ : EReal) < derivationOrderOn (frameFieldAlgClosure F) (fun h => continuousExtension D h)) {e : ℝ} (he : 0 < e) :
    HasUnitChartsInSlopeWindow F D U.adaptedTower.φ e (U.adaptedTower.tower.snoc U.denseBlock) := by
  intro Q hQ hg
  classical
  have I := denseCaseInputs_holds K F hstd
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h4, h5, -⟩ := allStatements_of_std K F hstd
  have hR1 : TopRequirementReducesToFiniteSet K F := topRequirementReducesToFiniteSet I.c1Basic h4 h5 I.c1L7
  have hF := hstd.2
  have hn : 0 < U.denseCard := hU.denseCard_pos
  have hTw := hU.isC4Tower
  have htopF : (U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks = algClosureInCompletion K := hTw.2.2.2.2.2.2
  let d0 : (U.adaptedTower.tower.snoc U.denseBlock).Index → Ω × ℝ := fun _ => (0, 0)
  let top : Finset Ω := (Q 0).required (U.adaptedTower.tower.snoc U.denseBlock).numBlocks d0 ∪ U.topLevelRequirements
  have htopO : (↑top : Set Ω) ⊆ normLeOneIn (algClosureInCompletion K) := by
    have h1 := (hQ 0).2.1 (U.adaptedTower.tower.snoc U.denseBlock).numBlocks d0
    rw [htopF] at h1
    simp only [top, Finset.coe_union]
    exact Set.union_subset h1 (BoundedCaseChoices.topLevelRequirements_subset_integers I hU)

  have hR := hR1 hstd U.adaptedTower.tower U.denseCard U.denseBlock hn hTw
  obtain ⟨ρ0, hρ0⟩ := exists_forall_mem_of_monotone_threshold top
    (fun h ρ => ∀ zd : BlockData Ω U.denseCard, IsBlockData K (U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks) U.denseBlock zd → (∀ l, ρ < zd.radius l) →
      h ∈ blockHenselization F (U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks) U.denseBlock zd ∧ ∃ S : Finset Ω, (↑S : Set Ω) ⊆ normLeOneIn (U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks) ∧
        ∀ c : TowerChart F (U.adaptedTower.tower.snoc U.denseBlock), c.IsTowerChart → c.lastBlockData = zd → (↑S : Set Ω) ⊆ c.stageRing U.adaptedTower.tower.numBlocks →
          h ∈ c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks)
    (fun h ρ ρ' hle hP zd hzd hlt => hP zd hzd (fun l => lt_of_le_of_lt hle (hlt l)))
    (fun h hh => hR h (htopO hh))

  obtain ⟨M, hM, hMgt⟩ := exists_mem_divisibleValueGroup_gt hstd.1.2.2
    (max (ρ0 + U.denseCard * |U.patternStep|) (max U.thickThreshold U.caseThreshold))
  have hM1 : ρ0 + U.denseCard * |U.patternStep| < M := lt_of_le_of_lt (le_max_left _ _) hMgt
  have hM2 : U.thickThreshold < M := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hMgt
  have hM3 : U.caseThreshold < M := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hMgt

  choose a ha hav using fun l => exists_nu_sub_gt_of_maxThick hTw.1 (hTw.2.2.1 l) (U.rhoPattern M l)
  let zd : BlockData Ω U.denseCard := ⟨a, U.rhoPattern M⟩
  have hzd : IsBlockData K (U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks) U.denseBlock zd := fun l => ⟨ha l, U.rhoPattern_mem_divisibleValueGroup hM hU.patternStep_mem_divisibleValueGroup l, hav l⟩
  have hρ : ∀ l, ρ0 < zd.radius l := fun l => by
    have := U.rhoPattern_ge M l
    show ρ0 < U.rhoPattern M l
    linarith

  have hS := fun h (hh : h ∈ top) => ((hρ0 h hh) zd hzd hρ).2
  choose Sf hSfO hSfm using hS
  let Sall : Finset Ω := top.attach.biUnion (fun h => Sf h.1 h.2)
  have hSallO : (↑Sall : Set Ω) ⊆ normLeOneIn (U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks) := by
    intro x hx
    simp only [Sall, Finset.coe_biUnion, Finset.mem_coe, Set.mem_iUnion] at hx
    obtain ⟨h, -, hx⟩ := hx
    exact hSfO h.1 h.2 hx

  let Qt : ℝ → RequirementRules U.adaptedTower.tower := fun γT =>
    ((U.caseRules .exponentAbovePhi id zd γT).union ((Q γT).restrictTo zd)).union (finsetAtTopRules U.adaptedTower.tower Sall)
  have hQt : ∀ γT, (Qt γT).IsAdmissible F := fun γT =>
    RequirementRules.union_isAdmissible (RequirementRules.union_isAdmissible (U.caseRules_isAdmissible .exponentAbovePhi id zd γT)
      (RequirementRules.restrictTo_isAdmissible _ (hQ _) zd)) (finsetAtTopRules_isAdmissible Sall hSallO)
  have hgt : GammaOnlyAtLevelZero Qt := by
    intro γ γ' j hj
    have ho := U.gammaOnlyAtLevelZero_caseRules .exponentAbovePhi id zd γ γ' j hj
    have hq := hg γ γ' j hj
    have hq' := hg γ γ' (U.adaptedTower.tower.numBlocks + 1) (by omega)
    simp only [Qt, RequirementRules.union, RequirementRules.restrictTo, ho.1, ho.2.1, ho.2.2.1, ho.2.2.2, hq.1,
      hq.2.1, hq.2.2.1, hq.2.2.2, hq'.2.1, hq'.2.2.1, hq'.2.2.2, true_and]
  obtain ⟨Dsh, hDsh, hphi⟩ := BoundedCaseChoices.exists_sharpDerivation_of_pattern (U := U) I hU hM hM2 hzd rfl
  obtain ⟨c0, hc0, γT, hγg, hγL, hγ1, hγ3, hmeet, V, hV, hVg, p, s, hsu, hs1⟩ :=
    thickTower_exists_unitChart hstd U.adaptedTower hU.isAdapted hlt Dsh hphi (min (U.stepWidth zd) e) (lt_min (U.stepWidth_pos zd hs0) he) Qt hQt hgt
  have hγ2 : γT < U.adaptedTower.φ + U.stepWidth zd := lt_of_lt_of_le hγ3 (by linarith [min_le_left (U.stepWidth zd) e])
  have hγe : γT < U.adaptedTower.φ + e := lt_of_lt_of_le hγ3 (by linarith [min_le_right (U.stepWidth zd) e])
  have hV' : ∀ h : U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks, (V h : Ω) = F.valuePow (-γT) * U.denseData.sharpDerivationFn zd U.coeffValBound h := fun h => by rw [hV h, hDsh h]
  have hmOwn : (U.caseRules .exponentAbovePhi id zd γT).Meets c0 :=
    RequirementRules.meets_union_left (RequirementRules.meets_union_left hmeet)
  have hmQ : ((Q γT).restrictTo zd).Meets c0 :=
    RequirementRules.meets_union_right (RequirementRules.meets_union_left hmeet)
  have hmS : (↑Sall : Set Ω) ⊆ c0.stageRing U.adaptedTower.tower.numBlocks := finset_subset_of_finsetAtTopRules_meets (RequirementRules.meets_union_right hmeet)

  let c : TowerChart F (U.adaptedTower.tower.snoc U.denseBlock) := TowerChart.snocWith (z := U.denseBlock) c0 zd
  have hcr : c.restrict = c0 := TowerChart.restrict_snocWith c0 zd
  have hcl : c.lastBlockData = zd := TowerChart.lastBlockData_snocWith c0 zd
  have hc : c.IsTowerChart := BoundedCaseChoices.isChart_snocWith_of_meets_caseRules I hU .exponentAbovePhi id hM hzd rfl hc0 γT hmOwn
  have hSc : (↑Sall : Set Ω) ⊆ c.stageRing U.adaptedTower.tower.numBlocks := by rw [← c.restrict_R_of_le U.adaptedTower.tower.numBlocks le_rfl, hcr]; exact hmS
  have htopR : ∀ h ∈ top, h ∈ c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks := by
    intro h hh
    refine hSfm h hh c hc hcl (fun x hx => hSc ?_)
    simp only [Sall, Finset.coe_biUnion, Finset.mem_coe, Set.mem_iUnion]
    exact ⟨⟨h, hh⟩, Finset.mem_attach _ _, hx⟩
  have htop' : (↑U.topLevelRequirements : Set Ω) ⊆ c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks :=
    fun x hx => htopR x (Finset.mem_union_right _ hx)
  have hmeetQ : (Q γT).Meets c := by
    apply RequirementRules.meets_of_restrictTo
    · rw [hcl, hcr]; exact hmQ
    · have e1 : (Q γT).required (U.adaptedTower.tower.numBlocks + 1) c.dataPairs = (Q 0).required (U.adaptedTower.tower.snoc U.denseBlock).numBlocks d0 :=
        req_top_eq_of_gammaOnlyAtLevelZero Q hQ hg (by simp) _ _ _
      rw [e1]
      intro x hx
      exact htopR x (Finset.mem_union_left _ hx)
  have hown : (U.caseRules .exponentAbovePhi id zd γT).Meets c.restrict := by rw [hcr]; exact hmOwn
  have hγLc : γT ∈ c.lattice := by rw [← hcr] at hγL; exact hγL

  obtain ⟨sG, g1, g2, g3, W1, W2, W3, gE, WE, p1, p2, p3, pE, hval⟩ :=
    BoundedCaseChoices.good_xpow_neg_gamma_on_chart_phiLtS I U hU hs0 hs0L hM hM3 hzd rfl hc hcl hown htop' hγg hγLc hγ2 V hV'
  let L' := (U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks
  let P : L' → Derivation k L' L' → Prop := fun g W => W ∈ c.logDerivations ∧ ∃ N ∈ c.lattice, (g : Ω) = F.valuePow N ∧
    (g : Ω) ∈ normLtOneInSubalgebra (c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks)
  have hPS : CodimOne.CurvesInputs.IsFiniteSmulSum P (∑ i ∈ sG, g1 i • W1 i + ∑ i, g2 i • W2 i + ∑ i, g3 i • W3 i + gE • WE) := by
    refine ((CodimOne.CurvesInputs.IsFiniteSmulSum.finsetSum _ _ fun i hi => CodimOne.CurvesInputs.IsFiniteSmulSum.smul (p1 i hi)).add
      (CodimOne.CurvesInputs.IsFiniteSmulSum.finsetSum _ _ fun i _ => CodimOne.CurvesInputs.IsFiniteSmulSum.smul (p2 i))).add
      (CodimOne.CurvesInputs.IsFiniteSmulSum.finsetSum _ _ fun i _ => CodimOne.CurvesInputs.IsFiniteSmulSum.smul (p3 i)) |>.add (CodimOne.CurvesInputs.IsFiniteSmulSum.smul pE)
  obtain ⟨m, g, W, hP, hsum⟩ := hPS
  have hVlam : V ∈ c.restrict.logDerivations := by rw [hcr]; exact hVg.1
  have hT' : (U.adaptedTower.tower.snoc U.denseBlock).IsBlockTower F := hU.isC4Tower.2.2.2.2.2.1
  have hzl : derivationExtendKillingAdjoined c V ∈ c.logDerivations := derivationExtendKillingAdjoined_mem_Lam I.standing I.c1L10 hT' hc I.c1L7 hVlam
  have hgR : ∀ i, (g i : Ω) ∈ c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks := fun i => by
    obtain ⟨-, N, -, -, hm⟩ := hP i; exact hm.1
  have hsumLam : (derivationExtendKillingAdjoined c V + ∑ i, g i • W i) ∈ c.logDerivations :=
    add_mem_Lam c hzl (sum_smul_mem_Lam c Finset.univ g W (fun i _ => hgR i) (fun i _ => (hP i).1))
  have hOL := ((I.c1L7 _ hT' c hc).2 _ le_rfl).1
  have hum : c.normalizedCoord (U.adaptedTower.tower.castSuccIdx U.denseBlock p) ∈ c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks := TowerChart.u_mem_R_length c _
  let s' : L' := ⟨c.normalizedCoord (U.adaptedTower.tower.castSuccIdx U.denseBlock p), (hOL hum).1⟩
  have hss : (s' : Ω) = s := by rw [hsu, ← hcr]; exact TowerChart.u_castSuccIdx c p
  refine ⟨c, hc, γT, hγg, hγLc, hγ1, hγe, hmeetQ, _, hsumLam, fun h => ?_, U.adaptedTower.tower.castSuccIdx U.denseBlock p, s', rfl, ?_⟩
  · rw [← hsum]
    have := hval h
    simpa only [add_assoc] using this
  · have e1 : (derivationExtendKillingAdjoined c V s' : Ω) = (V s : Ω) := by
      rw [← derivationToFun_apply_coe_intermediateField, hss, derivationExtendKillingAdjoined_apply_baseField I.standing I.c1L10 hT' hc V s.2, derivationToFun_apply_coe_intermediateField]
    have e2 : ‖(((∑ i, g i • W i) s' : L') : Ω)‖ < 1 := by
      rw [TowerChart.finsetSum_derivation_apply]
      push_cast
      refine Finset.sum_induction _ (fun z : Ω => ‖z‖ < 1) (fun a b ha hb' => lt_of_le_of_lt
        (IsUltrametricDist.norm_add_le_max a b) (max_lt ha hb')) (by simp) fun i _ => ?_
      obtain ⟨hW, N, -, -, hm⟩ := hP i
      change ‖((g i * W i s' : L') : Ω)‖ < 1
      rw [IntermediateField.coe_mul, norm_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hm.2 (hOL (hW.1 s' hum)).2
    rw [Derivation.add_apply, IntermediateField.coe_add,
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [e1, hs1]; exact e2.ne'), e1, hs1, max_eq_left e2.le]

end Foliation.Curves.Local.BoundedCase
