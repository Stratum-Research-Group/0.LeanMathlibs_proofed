import Foliation.Statement.CodimOneInputsSharpened
import Foliation.CodimOne.CurvesInputs.ThickCaseExport
namespace Foliation.CodimOne.CurvesInputs end Foliation.CodimOne.CurvesInputs

universe u

namespace Foliation.Curves.Local.BoundedCase

open Derivations BoundedCase
open ThickTowers
open NormalModule

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

namespace BoundedCaseChoices

variable {D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)}

theorem exists_chart_thickChartChoiceOrAlternative_margin (I : DenseCaseInputs K F) (U : BoundedCaseChoices K F D) (hU : U.IsGoodSetup) (hs0 : U.adaptedTower.φ < U.patternStep) (e : ℝ) (he : 0 < e) :
    ∀ M ∈ divisibleValueGroup K, U.thickThreshold < M → ∀ zd : BlockData Ω U.denseCard, IsBlockData K (U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks) U.denseBlock zd →
      zd.radius = U.rhoPattern M → ∀ Q : ℝ → RequirementRules U.adaptedTower.tower, (∀ γ, (Q γ).IsAdmissible F) → GammaOnlyAtLevelZero Q →
        ∃ (c0 : TowerChart F U.adaptedTower.tower) (γT : ℝ), c0.IsTowerChart ∧ (Q γT).Meets c0 ∧ U.ThickChartChoiceOrAlternative zd c0 γT ∧
          γT < U.adaptedTower.φ + e := by
  intro M hMg hM zd hzd hpat Q hQ hg
  obtain ⟨Dsh, hDsh, hphi⟩ := exists_sharpDerivation_of_pattern (U := U) I hU hMg hM hzd hpat
  obtain ⟨R, hR, γ, hγg, hγL, hγ1, hγ2, hQR, ⟨V, hV, hVg⟩, h0, h1⟩ :=
    I.existsGoodChartOfAdaptedTower I.standing (continuousExtension D) U.adaptedTower hU.isAdapted Dsh hphi (min (U.stepWidth zd) e) (lt_min (U.stepWidth_pos zd hs0) he) Q hQ hg
  have hγd : γ < U.adaptedTower.φ + U.stepWidth zd := lt_of_lt_of_le hγ2 (by linarith [min_le_left (U.stepWidth zd) e])
  have hγe : γ < U.adaptedTower.φ + e := lt_of_lt_of_le hγ2 (by linarith [min_le_right (U.stepWidth zd) e])
  refine ⟨R, γ, hR, hQR, ⟨⟨hγg, hγL, hγ1, hγd, V, fun h => by rw [hV h, hDsh h], hVg⟩, ?_⟩, hγe⟩
  rcases Nat.eq_zero_or_pos U.adaptedTower.tieLength with hi | hi
  · left
    obtain ⟨hγ0, -⟩ := h0 hi
    obtain ⟨hφ0, -⟩ := U.adaptedTower.noTie_spec hi
    rw [hγ0, hφ0]
  · rcases h1 hi with h | ⟨-, -, s, hs, hns⟩
    · exact Or.inl h
    · exact Or.inr ⟨s, hs, by rw [← hDsh s]; exact hns⟩

end BoundedCaseChoices

theorem _root_.Foliation.CodimOne.CurvesInputs.thickConclusionMargin_of_setup_ok (K : IntermediateField k Ω) (F : MonomialFrame K) : Statement.BoundedCaseChartExistsArbitrarilyClose K F := by
  intro hstd D U hU hs0 hs0L e he Q hQ hg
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
  obtain ⟨c0, γT, hc0, hmeet, hTCx, hγe⟩ := BoundedCaseChoices.exists_chart_thickChartChoiceOrAlternative_margin I U hU hs0 e he M hM hM2 zd hzd rfl Qt hQt hgt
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
  obtain ⟨⟨hγg, hγL, hγ1, hγ2, V, hV, hVg⟩, halt⟩ := hTCx
  have hown : (U.caseRules .exponentAbovePhi id zd γT).Meets c.restrict := by rw [hcr]; exact hmOwn
  have hγLc : γT ∈ c.lattice := by rw [← hcr] at hγL; exact hγL

  obtain ⟨Dsh, hDsh, hphi⟩ := BoundedCaseChoices.exists_sharpDerivation_of_pattern (U := U) I hU hM hM2 hzd rfl

  obtain ⟨sG, g1, g2, g3, W1, W2, W3, gE, WE, p1, p2, p3, pE, hval⟩ :=
    BoundedCaseChoices.good_xpow_neg_gamma_on_chart_phiLtS I U hU hs0 hs0L hM hM3 hzd rfl hc hcl hown htop' hγg hγLc hγ2 V hV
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
  refine ⟨c, hc, γT, hγg, hγLc, hγ1, ?_, hmeetQ, Dsh, BoundedCaseChoices.derivationOrderOn_dsharp_eq I hU Dsh hphi,
    fun hK => BoundedCaseChoices.dsharp_eq_zero_on_frameFieldAlgClosure I hU hK zd Dsh hDsh, V, fun h => by rw [hV h, hDsh h],
    by rw [hcr]; exact hVg, hzl, ?_, m, g, W, hP, hsumLam, ?_⟩
  · exact hγe
  · rcases halt with h | ⟨s, hs, hns⟩
    · exact Or.inl h
    · refine Or.inr ⟨s, by rw [hcr]; exact hs, ?_⟩
      rw [hV s]; exact hns
  · intro h
    rw [← hsum]
    have := hval h
    simpa only [add_assoc] using this

end Foliation.Curves.Local.BoundedCase
