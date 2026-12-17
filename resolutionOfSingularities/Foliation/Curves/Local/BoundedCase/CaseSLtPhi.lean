import Foliation.Curves.Local.BoundedCase.SharedCaseFacts

universe u

namespace Foliation.Curves.Local.BoundedCase

open Derivations BoundedCase
open ThickTowers
open NormalModule

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

namespace BoundedCaseChoices

variable {D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)}

theorem phi_le_phiL0 (I : DenseCaseInputs K F) (U : BoundedCaseChoices K F D) (hU : U.IsGoodSetup) :
    ((U.adaptedTower.φ : ℝ) : EReal) ≤ phiBaseField F D := by
  obtain ⟨hDD, hagree, hKhat⟩ := I.continuousExtensionOfBounded I.standing D hU.isStdDer hU.bddKa
  have hne := continuousExtension_ne_zero hU.isStdDer hagree
  have h2 := I.phiBaseFieldEqInfFrameCoeffs I.standing (continuousExtension D) hDD hne hKhat
  rw [frameCoeffsOfDerivation_continuousExtension_eq_frameCoeffs I.standing.2 hagree] at h2
  have h2' : derivationOrderOn (frameFieldAlgClosure F) (fun h => continuousExtension D h) = phiBaseField F D := h2
  rw [← h2', ← U.adaptedTower.hφ]
  unfold derivationOrder derivationOrderOn
  refine le_iInf fun h => le_iInf fun hh => ?_
  exact iInf₂_le (h : Ω) (fun e => hh (Subtype.ext e))

def ThickConclusionSLtPhi (U : BoundedCaseChoices K F D) (zd : BlockData Ω U.denseCard) (c0 : TowerChart F U.adaptedTower.tower) (_γT : ℝ) : Prop :=
  ∃ γ' : ℝ, γ' ∈ c0.lattice ∧ F.valuePow γ' ∈ normLtOneInSubalgebra (c0.stageRing U.adaptedTower.tower.numBlocks) ∧
    ∃ W ∈ c0.logDerivations, ∀ h : U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks,
      F.valuePow (-U.patternStep) * U.denseData.sharpDerivationFn zd U.coeffValBound (h : Ω) = F.valuePow γ' * ((W h : U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks) : Ω)

theorem exists_thickConclusionSLtPhi (I : DenseCaseInputs K F) (U : BoundedCaseChoices K F D) (hU : U.IsGoodSetup)
    (hsφ : newtonSlopeOfCoeffs U.α < ((U.adaptedTower.φ : ℝ) : EReal)) (hs0 : (U.patternStep : EReal) = newtonSlopeOfCoeffs U.α) :
    ∀ M ∈ divisibleValueGroup K, U.thickThreshold < M → ∀ zd : BlockData Ω U.denseCard, IsBlockData K (U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks) U.denseBlock zd →
      zd.radius = U.rhoPattern M → ∀ Q : ℝ → RequirementRules U.adaptedTower.tower, (∀ γ, (Q γ).IsAdmissible F) → GammaOnlyAtLevelZero Q →
        ∃ (c0 : TowerChart F U.adaptedTower.tower) (γT : ℝ), c0.IsTowerChart ∧ (Q γT).Meets c0 ∧ U.ThickConclusionSLtPhi zd c0 γT := by
  intro M hMg hMT zd hzd hpat Q hQ _hg
  obtain ⟨Dsh, hDsh, hphi⟩ := exists_sharpDerivation_of_pattern (U := U) I hU hMg hMT hzd hpat
  have hge := phi_le_derivationOrderOn_sharpDerivation (U := U) I hU Dsh hphi
  have hlt : (U.patternStep : EReal) < derivationOrderOn (U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks) (fun h => (Dsh h : Ω)) := by
    rw [hs0]; exact lt_of_lt_of_le hsφ hge
  obtain ⟨R, hR, hmeet, γ', hγ', hx, W, hW, hWe⟩ :=
    I.existsChartDerivationMonomialMultiple I.standing U.adaptedTower.tower U.adaptedTower.isMaxThick U.adaptedTower.elem_mem Dsh U.patternStep hU.patternStep_mem_divisibleValueGroup hlt (Q U.patternStep) (hQ U.patternStep)
  exact ⟨R, U.patternStep, hR, hmeet, γ', hγ', hx, W, hW, fun h => by rw [← hDsh h]; exact hWe h⟩

theorem good_on_chart_sLtPhi (I : DenseCaseInputs K F) (U : BoundedCaseChoices K F D) (hU : U.IsGoodSetup)
    (hsφ : newtonSlopeOfCoeffs U.α < ((U.adaptedTower.φ : ℝ) : EReal)) (hs0 : (U.patternStep : EReal) = newtonSlopeOfCoeffs U.α) :
    ∀ M ∈ divisibleValueGroup K, U.caseThreshold < M → ∀ zd : BlockData Ω U.denseCard, IsBlockData K (U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks) U.denseBlock zd →
      zd.radius = U.rhoPattern M → ∀ (c : TowerChart F (U.adaptedTower.tower.snoc U.denseBlock)) (γT : ℝ), c.IsTowerChart → c.lastBlockData = zd →
      (U.caseRules .exponentBelowPhi (fun _ => U.patternStep) zd γT).Meets c.restrict → U.ThickConclusionSLtPhi zd c.restrict γT →
      (↑U.topLevelRequirements : Set Ω) ⊆ c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks →
      U.patternStep ∈ c.lattice ∧
        ∃ θ : Derivation k ((U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks)
            ((U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks),
          (∀ h : (U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks,
            (θ h : Ω) = F.valuePow (-U.patternStep) * derivationToFun D (h : Ω)) ∧ IsGoodLogDerivation c θ := by
  intro M hMg hM zd hzd hpat c γT hc hcl hown hTC htop
  classical

  have hF : F.IsMonomialFrame := I.standing.2
  have hn : 0 < U.denseCard := hU.denseCard_pos
  have hT : U.adaptedTower.tower.IsBlockTower F := hU.isC4Tower.1.1
  have hT' : (U.adaptedTower.tower.snoc U.denseBlock).IsBlockTower F := hU.isC4Tower.2.2.2.2.2.1
  have htopF : (U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks = algClosureInCompletion K := hU.isC4Tower.2.2.2.2.2.2
  have hc0 : c.restrict.IsTowerChart := ((TowerChart.isChart_snoc_iff c).1 hc).1
  have LF := localChartFacts_of_meets I hU .exponentBelowPhi (fun _ => U.patternStep) hMg hM hzd hpat hc hcl γT hown htop
  have CF := LF.caseChartProperties
  have ft := topLevelRegularity_of_isChart I.c1L7 hT' c hc
  have hRnorm : ∀ x ∈ c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks, ‖x‖ ≤ 1 := fun x hx => (ft.subset_normLeOneIn hx).2
  have hRtop : ∀ x ∈ c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks, x ∈ (U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks :=
    fun x hx => (ft.subset_normLeOneIn hx).1
  have hR0top : ∀ x ∈ c.stageRing 0, x ∈ c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks := fun x hx =>
    monotone_R c (Nat.zero_le _) hx
  have hLJ0 : ∀ γ ∈ divisibleValueGroup K, F.valuePow γ ∈ U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks := fun γ hγ =>
    (I.c1Basic.2.2.2.1 U.adaptedTower.tower hT 0 U.adaptedTower.tower.numBlocks (Nat.zero_le _)).1 (I.c1Basic.1 γ hγ)
  have hLJtop : ∀ x ∈ U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks, x ∈ (U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks :=
    fun x hx => topField_le_snoc_topField (F := F) U.adaptedTower.tower U.denseBlock hx
  have hxT : ∀ γ ∈ divisibleValueGroup K, F.valuePow γ ∈ (U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks :=
    fun γ hγ => hLJtop _ (hLJ0 γ hγ)
  have hLatG : ∀ e ∈ c.lattice, e ∈ divisibleValueGroup K := fun e he => chart_mem_divisibleValueGroup_of_mem_lat c hc.isBaseChart he
  have hs0g : U.patternStep ∈ divisibleValueGroup K := hU.patternStep_mem_divisibleValueGroup
  have hs0L : U.patternStep ∈ c.lattice := CF.gam_mem_Lat hs0g

  have hsφ' : U.patternStep < U.adaptedTower.φ := by
    have := hsφ; rw [← hs0] at this; exact EReal.coe_lt_coe_iff.mp this
  have hφL0 := phi_le_phiL0 I U hU
  have hthr : U.caseThreshold < M := hM
  unfold caseThreshold at hthr
  have hρ := U.rhoPattern_lower_le_rhoMin hn hpat
  have hσle := CF.σle
  have hNS := LF.le_nStarOfChart
  have hC0 : 0 ≤ U.coeffValBound := hU.isCBound.2.1
  have hCg : U.coeffValBound ∈ divisibleValueGroup K := hU.isCBound.1
  have a1 := le_abs_self U.coeffValBound
  have a2 := le_abs_self U.flatEtaReal
  have a3 := le_abs_self U.patternStep
  have a4 := abs_nonneg U.evalBound
  have a5 := abs_nonneg U.adaptedTower.φ
  have a6 := abs_nonneg U.patternStep
  have a7 : 0 ≤ (U.denseCard : ℝ) * |U.patternStep| := mul_nonneg (Nat.cast_nonneg _) a6
  have a8 : 4 * ((U.denseCard : ℝ) + 1) * |U.patternStep| = 4 * ((U.denseCard : ℝ) * |U.patternStep|) + 4 * |U.patternStep| := by ring
  have hC1 : lossBound U.denseCard U.patternStep U.coeffValBound U.flatEtaReal = 3 * U.coeffValBound + U.flatEtaReal + 2 * (U.denseCard : ℝ) * |U.patternStep| := rfl
  have a9 : 2 * (U.denseCard : ℝ) * |U.patternStep| = 2 * ((U.denseCard : ℝ) * |U.patternStep|) := by ring
  have hMC : 0 < M - lossBound U.denseCard U.patternStep U.coeffValBound U.flatEtaReal - U.patternStep := by rw [hC1]; linarith
  have hEpos : 0 < U.denseData.minDenseExponent zd - U.coeffValBound - U.denseData.thickExponentDefect c - U.patternStep := by linarith
  have hNpos : 0 < U.denseData.thresholdExponent M U.patternStep U.coeffValBound (U.denseData.thickExponentDefect c) - U.patternStep := by linarith

  have hown' : (rulesOfLists U.adaptedTower.tower F (U.ringRequirements zd) (U.residueRequirements zd) (U.latticeRequirements zd U.patternStep)
      (U.positiveExponentRequirements .exponentBelowPhi zd γT U.patternStep)).Meets c.restrict := hown
  have hCL : U.coeffValBound ∈ c.lattice := rulesOfLists_meets_mem_lattice hown' (U.mem_latticeRequirements_of_mem_constants zd _ _ (by simp)) hCg
  have hσg : U.denseData.thickExponentDefect c ∈ divisibleValueGroup K := by
    have hRf : U.flatChart.IsTowerChart := hU.isStandard.flatChart_isChart
    refine Submodule.sum_mem _ fun p _ => sub_mem ?_ ?_
    · exact (hc0.isBlockData p.1 p.2).2.1
    · exact (hRf.isBlockData p.1 p.2).2.1
  have h2C : 2 * U.coeffValBound ∈ c.lattice := by rw [two_mul]; exact add_mem hCL hCL
  have hσL : U.denseData.thickExponentDefect c ∈ c.lattice := by
    have h1 : U.evalBound - 2 * U.coeffValBound - U.rhoExcess c.restrict.dataPairs ∈ c.lattice := by
      refine rulesOfLists_meets_mem_lattice hown' (U.mem_latticeRequirements_of_mem_constants zd _ _ (by simp)) ?_
      exact sub_mem (sub_mem hU.evalBound_mem_divisibleValueGroup (hLatG _ h2C)) hσg
    have h2 : U.rhoExcess c.restrict.dataPairs = U.denseData.thickExponentDefect c := rfl
    rw [h2] at h1
    have := sub_mem (sub_mem CF.evalBound_mem_lat h2C) h1
    simpa using this
  have hρL : U.denseData.minDenseExponent zd ∈ c.lattice := CF.admissible.minDenseExponent_mem_lat
  have hNL : U.denseData.thresholdExponent M U.patternStep U.coeffValBound (U.denseData.thickExponentDefect c) ∈ c.lattice := CF.thresholdExponent_mem_Lat

  have hP : ∀ e, e ∈ caseExponents .exponentBelowPhi (U.scaledGCoeff zd) (phiBaseField F D) (U.denseData.minDenseExponent zd) U.coeffValBound (U.denseData.thickExponentDefect c)
      (U.denseData.thresholdExponent M U.patternStep U.coeffValBound (U.denseData.thickExponentDefect c)) U.patternStep U.adaptedTower.φ γT U.patternStep → e ∈ divisibleValueGroup K → 0 < e →
      F.valuePow e ∈ normLtOneInSubalgebra (c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks) := fun e hm hg hp =>
    ⟨hR0top _ (CF.xpow_mem_normLtOneInSubalgebra_of_mem_caseExponents e hm hg hp).1, (CF.xpow_mem_normLtOneInSubalgebra_of_mem_caseExponents e hm hg hp).2⟩
  have hmemE : U.denseData.minDenseExponent zd - U.coeffValBound - U.denseData.thickExponentDefect c - U.patternStep ∈ caseExponents .exponentBelowPhi (U.scaledGCoeff zd) (phiBaseField F D)
      (U.denseData.minDenseExponent zd) U.coeffValBound (U.denseData.thickExponentDefect c) (U.denseData.thresholdExponent M U.patternStep U.coeffValBound (U.denseData.thickExponentDefect c)) U.patternStep U.adaptedTower.φ γT U.patternStep := by
    simp [caseExponents]
  have hmemN : U.denseData.thresholdExponent M U.patternStep U.coeffValBound (U.denseData.thickExponentDefect c) - U.patternStep ∈ caseExponents .exponentBelowPhi (U.scaledGCoeff zd) (phiBaseField F D)
      (U.denseData.minDenseExponent zd) U.coeffValBound (U.denseData.thickExponentDefect c) (U.denseData.thresholdExponent M U.patternStep U.coeffValBound (U.denseData.thickExponentDefect c)) U.patternStep U.adaptedTower.φ γT U.patternStep := by
    simp [caseExponents]
  have hmemG : ∀ j, U.scaledGCoeff zd j ≠ 0 → addValReal (U.scaledGCoeff zd j) - U.patternStep ∈ caseExponents .exponentBelowPhi (U.scaledGCoeff zd) (phiBaseField F D)
      (U.denseData.minDenseExponent zd) U.coeffValBound (U.denseData.thickExponentDefect c) (U.denseData.thresholdExponent M U.patternStep U.coeffValBound (U.denseData.thickExponentDefect c)) U.patternStep U.adaptedTower.φ γT U.patternStep := by
    intro j hj
    simp only [caseExponents, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Or.inr (Or.inl ⟨j, hj, rfl⟩)

  have hell : ∀ i, F.valuePow (-U.patternStep) * U.denseData.logDerivativeOfMonomial zd i ∈ c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks ∧
      ‖F.valuePow (-U.patternStep) * U.denseData.logDerivativeOfMonomial zd i‖ < 1 := by
    rcases phiL0_eq_zero_or_top_of_isNormalised hU.isNormalised with h0 | h0
    · have hφ0 : U.adaptedTower.φ ≤ 0 := by
        rw [h0] at hφL0; exact_mod_cast hφL0
      have hs : U.patternStep < 0 := lt_of_lt_of_le hsφ' hφ0
      have hm : (phiBaseField F D).toReal - U.patternStep ∈ caseExponents .exponentBelowPhi (U.scaledGCoeff zd) (phiBaseField F D) (U.denseData.minDenseExponent zd) U.coeffValBound
          (U.denseData.thickExponentDefect c) (U.denseData.thresholdExponent M U.patternStep U.coeffValBound (U.denseData.thickExponentDefect c)) U.patternStep U.adaptedTower.φ γT U.patternStep := by
        simp [caseExponents, h0]
      have hx := hP _ hm (by rw [h0]; simpa using neg_mem hs0g) (by rw [h0]; simp; linarith)
      rw [h0, EReal.toReal_zero, zero_sub] at hx
      intro i
      have he := LF.monomialLogDer_mem_chartRing_of_phiBaseField_eq_zero h0 i
      exact ⟨mul_mem hx.1 he, norm_mul_lt_one_of_lt_of_le hx.2 (hRnorm _ he)⟩
    · intro i
      rw [LF.monomialLogDer_eq_zero_of_phiBaseField_eq_top h0 i, mul_zero, norm_zero]
      exact ⟨zero_mem _, one_pos⟩

  have hmg : 0 < finMin U.denseCard hn (U.zDataMargin zd) := by
    unfold finMin; exact (Finset.lt_inf'_iff _).mpr fun q _ => LF.margin_pos q
  have hGv : ∀ j, U.scaledGCoeff zd j ≠ 0 → U.patternStep < addValReal (U.scaledGCoeff zd j) := by
    intro j hj
    have h := LF.le_nu_scaledGCoeff hn j
    rw [nu_eq_neg_log_norm hj] at h
    have h' := EReal.coe_le_coe_iff.mp h
    rw [min_eq_right hsφ'.le] at h'
    have : U.patternStep < min (U.patternStep + finMin U.denseCard hn (U.zDataMargin zd)) (M - lossBound U.denseCard U.patternStep U.coeffValBound U.flatEtaReal) :=
      lt_min (by linarith) (by linarith)
    exact lt_of_lt_of_le this h'

  have hHd : ∀ i q, ‖U.scaledHCoeff zd i q - U.residueHMatrix zd i q‖ < 1 := by
    intro i q
    rcases LF.scaledHCoeff_sub_residue_monomialUnit i q with h | ⟨hp, hm⟩
    · rw [h, norm_zero]; exact one_pos
    · rw [norm_eq_exp_neg_addValReal hm.1]; exact Real.exp_lt_one_iff.mpr (by linarith)

  have hBnil : ¬ IsNilpotent (U.residueHMatrix zd) := LF.not_isNilpotent_residueHMatrix_iff.2 hs0.symm
  have hBk : ∀ i q, U.residueHMatrix zd i q ∈ residueCoordAlgClosure F := fun i q => (LF.residueHMatrix_mem_residueFields i q).2
  have hBpow : ∀ N i q, (U.residueHMatrix zd ^ N) i q ∈ residueCoordAlgClosure F := by
    intro N
    induction N with
    | zero =>
      intro i q
      rw [pow_zero, Matrix.one_apply]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    | succ N ih =>
      intro i q
      rw [pow_succ, Matrix.mul_apply]
      exact sum_mem fun r _ => mul_mem (ih i r) (hBk r q)
  have hBn : ∀ i q, ‖U.residueHMatrix zd i q‖ ≤ 1 := by
    intro i q
    by_cases h : U.residueHMatrix zd i q = 0
    · rw [h, norm_zero]; exact zero_le_one
    · exact (I.c1L1.1 _ (hBk i q) h).le

  obtain ⟨γ', hγ'L, hxγ', W, hW, hWe⟩ := hTC
  have hγ'g : γ' ∈ divisibleValueGroup K := hLatG _ hγ'L
  obtain ⟨gV, hgV⟩ : ∃ gV : U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks, (gV : Ω) = F.valuePow γ' := ⟨⟨F.valuePow γ', hLJ0 _ hγ'g⟩, rfl⟩
  have hV : gV • W ∈ c.restrict.logDerivations := smul_mem_Lam c.restrict gV (by rw [hgV]; exact hxγ'.1) hW
  obtain ⟨H0, hH0⟩ : ∃ H0 : Fin U.denseCard → Fin U.denseCard → (U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks,
      ∀ i q, (H0 i q : Ω) = U.scaledHCoeff zd i q - if i = q then F.valuePow (-U.patternStep) * U.denseData.logDerivativeOfMonomial zd i else 0 :=
    ⟨fun i q => ⟨U.scaledHCoeff zd i q - if i = q then F.valuePow (-U.patternStep) * U.denseData.logDerivativeOfMonomial zd i else 0,
      sub_mem (hLJtop _ (LF.scaledHCoeff_mem_base i q)) (by
        split_ifs
        · exact hRtop _ (hell i).1
        · exact zero_mem _)⟩, fun _ _ => rfl⟩
  have hH0R : ∀ i q, (H0 i q : Ω) ∈ c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks := by
    intro i q
    rw [hH0]
    refine sub_mem (LF.scaledHCoeff_mem_chartRing i q) ?_
    split_ifs
    · exact (hell i).1
    · exact zero_mem _
  have hnil : ∀ N : ℕ, ∃ i q, ¬ ‖((Matrix.of fun i q => (H0 i q : Ω)) ^ N) i q‖ < 1 := by
    intro N
    have hAn : ∀ i q, ‖(Matrix.of fun i q => (H0 i q : Ω)) i q‖ ≤ 1 := fun i q => hRnorm _ (hH0R i q)
    have hAB : ∀ i q, ‖(Matrix.of fun i q => (H0 i q : Ω)) i q - U.residueHMatrix zd i q‖ < 1 := by
      intro i q
      rw [Matrix.of_apply, hH0]
      have e : U.scaledHCoeff zd i q - (if i = q then F.valuePow (-U.patternStep) * U.denseData.logDerivativeOfMonomial zd i else 0) - U.residueHMatrix zd i q =
          (U.scaledHCoeff zd i q - U.residueHMatrix zd i q) + -(if i = q then F.valuePow (-U.patternStep) * U.denseData.logDerivativeOfMonomial zd i else 0) := by ring
      rw [e]
      refine ultrametric_norm_add_lt_one (hHd i q) ?_
      rw [norm_neg]
      split_ifs
      · exact (hell i).2
      · rw [norm_zero]; exact one_pos
    obtain ⟨-, -, h3⟩ := matrix_pow_congr_mod_small _ _ hAn hBn hAB N
    obtain ⟨i, q, hiq⟩ : ∃ i q, (U.residueHMatrix zd ^ N) i q ≠ 0 := by
      by_contra h
      push Not at h
      exact hBnil ⟨N, Matrix.ext fun i q => by simpa using h i q⟩
    have h1 : ‖(U.residueHMatrix zd ^ N) i q‖ = 1 := I.c1L1.1 _ (hBpow N i q) hiq
    refine ⟨i, q, fun hlt => ?_⟩
    have e : (U.residueHMatrix zd ^ N) i q = ((Matrix.of fun i q => (H0 i q : Ω)) ^ N) i q +
        -(((Matrix.of fun i q => (H0 i q : Ω)) ^ N) i q - (U.residueHMatrix zd ^ N) i q) := by ring
    have : ‖(U.residueHMatrix zd ^ N) i q‖ < 1 := by
      rw [e]; exact ultrametric_norm_add_lt_one hlt (by rw [norm_neg]; exact h3 i q)
    linarith
  have hX0 : IsGoodLogDerivation c (derivationExtendKillingAdjoined c (gV • W) + linearAdjoinedCoordDerivation c H0) :=
    isGoodLogDerivation_extend_add_linear I.standing I.c1L10 hT' hc I.c1L7 (gV • W) hV H0 hH0R (Or.inr hnil)

  have hgE : U.denseData.minDenseExponent zd - U.coeffValBound - U.denseData.thickExponentDefect c ∈ divisibleValueGroup K :=
    hLatG _ (sub_mem (sub_mem hρL hCL) hσL)
  obtain ⟨eN, heN⟩ : ∃ eN : ℝ, eN = U.denseData.thresholdExponent M U.patternStep U.coeffValBound (U.denseData.thickExponentDefect c) - U.patternStep := ⟨_, rfl⟩
  obtain ⟨eE, heE⟩ : ∃ eE : ℝ, eE = U.denseData.minDenseExponent zd - U.coeffValBound - U.denseData.thickExponentDefect c - U.patternStep := ⟨_, rfl⟩
  have heNL : eN ∈ c.lattice := by rw [heN]; exact sub_mem hNL hs0L
  have heEL : eE ∈ c.lattice := by rw [heE]; exact sub_mem (sub_mem (sub_mem hρL hCL) hσL) hs0L
  have hmonoN : F.valuePow eN ∈ normLtOneInSubalgebra (c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks) := by
    rw [heN]; exact hP _ hmemN (hLatG _ (heN ▸ heNL)) hNpos
  have hmonoE : F.valuePow eE ∈ normLtOneInSubalgebra (c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks) := by
    rw [heE]; exact hP _ hmemE (hLatG _ (heE ▸ heEL)) hEpos
  obtain ⟨eG, heG⟩ : ∃ eG : Fin U.denseCard → ℝ, ∀ j, eG j =
      if U.scaledGCoeff zd j = 0 then eN else addValReal (U.scaledGCoeff zd j) - U.patternStep := ⟨_, fun _ => rfl⟩
  have hvG : ∀ j, U.scaledGCoeff zd j ≠ 0 → addValReal (U.scaledGCoeff zd j) ∈ c.lattice := fun j h => (LF.scaledGCoeff_monomialUnit j h).2.1
  have heGm : ∀ j, eG j ∈ c.lattice ∧ F.valuePow (eG j) ∈ normLtOneInSubalgebra (c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks) := by
    intro j
    rw [heG j]
    split_ifs with h
    · exact ⟨heNL, hmonoN⟩
    · exact ⟨sub_mem (hvG j h) hs0L,
        hP _ (hmemG j h) (hLatG _ (sub_mem (hvG j h) hs0L)) (by linarith [hGv j h])⟩

  obtain ⟨gG, hgG⟩ : ∃ gG : Fin U.denseCard → (U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks,
      ∀ j, (gG j : Ω) = F.valuePow (eG j) := ⟨fun j => ⟨_, hxT _ (hLatG _ (heGm j).1)⟩, fun _ => rfl⟩
  obtain ⟨uG, huG⟩ : ∃ uG : Fin U.denseCard → (U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks,
      ∀ j, (uG j : Ω) = if U.scaledGCoeff zd j = 0 then 0 else F.valuePow (-addValReal (U.scaledGCoeff zd j)) * U.scaledGCoeff zd j :=
    ⟨fun j => ⟨if U.scaledGCoeff zd j = 0 then 0 else F.valuePow (-addValReal (U.scaledGCoeff zd j)) * U.scaledGCoeff zd j, by
      split_ifs with h
      · exact zero_mem _
      · exact mul_mem (hxT _ (neg_mem (I.c1D1.1 _ h))) (hLJtop _ (LF.scaledGCoeff_mem_base j))⟩, fun _ => rfl⟩
  have huGR : ∀ j, (uG j : Ω) ∈ c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks := by
    intro j
    rw [huG j]
    split_ifs with h
    · exact zero_mem _
    · exact restr_R_subset_snoc_R I.standing I.c1L10 hT' hc _ (LF.scaledGCoeff_monomialUnit j h).2.2.1
  have hGprod : ∀ j, (gG j : Ω) * (uG j : Ω) = F.valuePow (-U.patternStep) * U.scaledGCoeff zd j := by
    intro j
    rw [hgG j, huG j, heG j]
    by_cases h : U.scaledGCoeff zd j = 0
    · simp [h]
    · rw [if_neg h, if_neg h, ← mul_assoc,
        ← xpow_add_of_mem_divisibleValueGroup hF (sub_mem (I.c1D1.1 _ h) hs0g) (neg_mem (I.c1D1.1 _ h))]
      congr 2
      ring
  obtain ⟨uN, huN⟩ : ∃ uN : Fin U.denseCard → (U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks,
      ∀ i, (uN i : Ω) = F.valuePow (-(U.denseData.thresholdExponent M U.patternStep U.coeffValBound (U.denseData.thickExponentDefect c))) *
        (derivationToFun D (c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock i)) - (U.scaledGCoeff zd i + F.valuePow U.patternStep *
          ∑ q, U.scaledHCoeff zd i q * c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock q) - U.denseData.logDerivativeOfMonomial zd i * c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock i))) :=
    ⟨fun i => ⟨_, hRtop _ (LF.derivation_newCoord_congr i)⟩, fun _ => rfl⟩
  have huNR : ∀ i, (uN i : Ω) ∈ c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks := fun i => by rw [huN i]; exact LF.derivation_newCoord_congr i
  obtain ⟨gN, hgN⟩ : ∃ gN : (U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks, (gN : Ω) = F.valuePow eN :=
    ⟨⟨_, hxT _ (hLatG _ heNL)⟩, rfl⟩
  obtain ⟨gE, hgE'⟩ : ∃ gE : (U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks, (gE : Ω) = F.valuePow eE :=
    ⟨⟨_, hxT _ (hLatG _ heEL)⟩, rfl⟩
  obtain ⟨θerr, hθL, hθLJ, hθz⟩ := exists_errorDerivation (U := U) I hU CF.admissible

  have hbdL : ∀ j, c.basisDerivation (.inr (.inr (U.adaptedTower.tower.lastIdx U.denseBlock j))) ∈ c.logDerivations := fun j =>
    basisDerivation_mem_Lam I.c1L10 hT' c hc _
  have hX1 : IsGoodLogDerivation c (derivationExtendKillingAdjoined c (gV • W) + linearAdjoinedCoordDerivation c H0 +
      ∑ j, gG j • (uG j • c.basisDerivation (.inr (.inr (U.adaptedTower.tower.lastIdx U.denseBlock j))))) :=
    isGoodLogDerivation_add_perturbation_sum I.c1L12 hT' hc Finset.univ hX0 gG
      (fun j => uG j • c.basisDerivation (.inr (.inr (U.adaptedTower.tower.lastIdx U.denseBlock j))))
      (fun j _ => smul_mem_Lam c _ (huGR j) (hbdL j))
      (fun j _ => ⟨eG j, (heGm j).1, hgG j, by rw [hgG j]; exact (heGm j).2⟩)
  have hX2 : IsGoodLogDerivation c (derivationExtendKillingAdjoined c (gV • W) + linearAdjoinedCoordDerivation c H0 +
      ∑ j, gG j • (uG j • c.basisDerivation (.inr (.inr (U.adaptedTower.tower.lastIdx U.denseBlock j)))) +
      ∑ j, gN • (uN j • c.basisDerivation (.inr (.inr (U.adaptedTower.tower.lastIdx U.denseBlock j))))) :=
    isGoodLogDerivation_add_perturbation_sum I.c1L12 hT' hc Finset.univ hX1 (fun _ => gN)
      (fun j => uN j • c.basisDerivation (.inr (.inr (U.adaptedTower.tower.lastIdx U.denseBlock j))))
      (fun j _ => smul_mem_Lam c _ (huNR j) (hbdL j))
      (fun j _ => ⟨eN, heNL, hgN, by rw [hgN]; exact hmonoN⟩)
  have hX3 : IsGoodLogDerivation c (derivationExtendKillingAdjoined c (gV • W) + linearAdjoinedCoordDerivation c H0 +
      ∑ j, gG j • (uG j • c.basisDerivation (.inr (.inr (U.adaptedTower.tower.lastIdx U.denseBlock j)))) +
      ∑ j, gN • (uN j • c.basisDerivation (.inr (.inr (U.adaptedTower.tower.lastIdx U.denseBlock j)))) + gE • θerr) :=
    isGoodLogDerivation_add_perturbation I.c1L12 hT' hc hX2 hθL ⟨eE, heEL, hgE', by rw [hgE']; exact hmonoE⟩

  have hgK : F.valuePow (-U.patternStep) ∈ algClosureInCompletion K := htopF ▸ hxT _ (neg_mem hs0g)
  have h1 : ∀ s ∈ U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks, derivationToFun (derivationExtendKillingAdjoined c (gV • W) + linearAdjoinedCoordDerivation c H0 +
      ∑ j, gG j • (uG j • c.basisDerivation (.inr (.inr (U.adaptedTower.tower.lastIdx U.denseBlock j)))) +
      ∑ j, gN • (uN j • c.basisDerivation (.inr (.inr (U.adaptedTower.tower.lastIdx U.denseBlock j)))) + gE • θerr) s =
      F.valuePow (-U.patternStep) * derivationToFun D s := by
    intro s hs
    have hz : ∀ l, derivationToFun (c.basisDerivation (.inr (.inr (U.adaptedTower.tower.lastIdx U.denseBlock l)))) s = 0 := fun l =>
      basisDerivation_lastIdx_eq_zero_of_mem_base I.standing I.c1L10 hT' hc l hs
    simp only [derivationToFun_add, derivationToFun_sum, derivationToFun_smul, hz, mul_zero, Finset.sum_const_zero, add_zero,
      derivationExtendKillingAdjoined_apply_baseField I.standing I.c1L10 hT' hc _ hs, linearAdjoinedCoordDerivation_apply_baseField I.standing I.c1L10 hT' hc _ hs]
    rw [derivationToFun_apply_of_mem W hs, hgV, hgE']
    have hTCs := hWe ⟨s, hs⟩
    have herr := hθLJ s hs
    have hxE : F.valuePow eE = F.valuePow (-U.patternStep) * F.valuePow (U.denseData.minDenseExponent zd - U.coeffValBound - U.denseData.thickExponentDefect c) := by
      rw [← xpow_add_of_mem_divisibleValueGroup hF (neg_mem hs0g) hgE, heE]
      congr 1
      ring
    rw [hxE, mul_assoc, herr]
    have e : F.valuePow γ' * ((W ⟨s, hs⟩ : U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks) : Ω) =
        F.valuePow (-U.patternStep) * U.denseData.sharpDerivationFn zd U.coeffValBound s := hTCs.symm
    rw [e]
    ring
  have h2 : ∀ i, derivationToFun (derivationExtendKillingAdjoined c (gV • W) + linearAdjoinedCoordDerivation c H0 +
      ∑ j, gG j • (uG j • c.basisDerivation (.inr (.inr (U.adaptedTower.tower.lastIdx U.denseBlock j)))) +
      ∑ j, gN • (uN j • c.basisDerivation (.inr (.inr (U.adaptedTower.tower.lastIdx U.denseBlock j)))) + gE • θerr)
        (c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock i)) = F.valuePow (-U.patternStep) * derivationToFun D (c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock i)) := by
    intro i
    have hd : ∀ j, derivationToFun (c.basisDerivation (.inr (.inr (U.adaptedTower.tower.lastIdx U.denseBlock j)))) (c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock i)) =
        if j = i then 1 else 0 := fun j => basisDerivation_lastIdx_apply_u_lastIdx I.standing I.c1L10 hT' hc j i
    rw [derivationToFun_add, derivationToFun_add, derivationToFun_add, derivationToFun_add, derivationExtendKillingAdjoined_apply_adjoinedCoord I.standing I.c1L10 hT' hc,
      linearAdjoinedCoordDerivation_apply_adjoinedCoord I.standing I.c1L10 hT' hc, derivationToFun_sum, derivationToFun_sum, derivationToFun_smul, hθz i, mul_zero, add_zero,
      zero_add]
    have hs1 : ∑ j, derivationToFun (gG j • (uG j • c.basisDerivation (.inr (.inr (U.adaptedTower.tower.lastIdx U.denseBlock j)))))
        (c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock i)) = F.valuePow (-U.patternStep) * U.scaledGCoeff zd i := by
      rw [Finset.sum_eq_single i]
      · rw [derivationToFun_smul, derivationToFun_smul, hd i, if_pos rfl, mul_one, hGprod]
      · intro j _ hj
        rw [derivationToFun_smul, derivationToFun_smul, hd j, if_neg hj, mul_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hs2 : ∑ j, derivationToFun (gN • (uN j • c.basisDerivation (.inr (.inr (U.adaptedTower.tower.lastIdx U.denseBlock j)))))
        (c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock i)) = F.valuePow eN * (uN i : Ω) := by
      rw [Finset.sum_eq_single i]
      · rw [derivationToFun_smul, derivationToFun_smul, hd i, if_pos rfl, mul_one, hgN]
      · intro j _ hj
        rw [derivationToFun_smul, derivationToFun_smul, hd j, if_neg hj, mul_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hs3 : ∑ q, (H0 i q : Ω) * c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock q) =
        ∑ q, U.scaledHCoeff zd i q * c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock q) -
          F.valuePow (-U.patternStep) * U.denseData.logDerivativeOfMonomial zd i * c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock i) := by
      simp only [hH0, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
    rw [hs1, hs2, hs3, huN i, heN]
    have hNg : U.denseData.thresholdExponent M U.patternStep U.coeffValBound (U.denseData.thickExponentDefect c) ∈ divisibleValueGroup K := hLatG _ hNL
    have e1 : F.valuePow (U.denseData.thresholdExponent M U.patternStep U.coeffValBound (U.denseData.thickExponentDefect c) - U.patternStep) *
        F.valuePow (-(U.denseData.thresholdExponent M U.patternStep U.coeffValBound (U.denseData.thickExponentDefect c))) = F.valuePow (-U.patternStep) := by
      rw [← xpow_add_of_mem_divisibleValueGroup hF (sub_mem hNg hs0g) (neg_mem hNg)]
      congr 1
      ring
    have e2 : F.valuePow (-U.patternStep) * F.valuePow U.patternStep = 1 := xpow_neg_mul_xpow hF hs0g
    linear_combination
      (derivationToFun D (c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock i)) - (U.scaledGCoeff zd i + F.valuePow U.patternStep *
          ∑ q, U.scaledHCoeff zd i q * c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock q) - U.denseData.logDerivativeOfMonomial zd i * c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock i))) * e1 -
      (∑ q, U.scaledHCoeff zd i q * c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock q)) * e2
  exact ⟨hs0L, _, eq_smul_of_agree_on_base_and_adjoined I.standing I.c1L10 hT' hc htopF D hgK _ h1 h2, hX3⟩

theorem denseCase_sLtPhi (I : DenseCaseInputs K F) (U : BoundedCaseChoices K F D) (hU : U.IsGoodSetup)
    (hsφ : newtonSlopeOfCoeffs U.α < ((U.adaptedTower.φ : ℝ) : EReal)) (hs0 : (U.patternStep : EReal) = newtonSlopeOfCoeffs U.α) :
    Nonempty (DenseCase K F D U.adaptedTower.tower U.denseBlock) :=
  ⟨denseCaseOfParts I U hU .exponentBelowPhi (fun _ => U.patternStep) U.ThickConclusionSLtPhi (fun _ _ _ => U.patternStep)
    (exists_thickConclusionSLtPhi I U hU hsφ hs0) (fun _ _ _ _ _ => hU.patternStep_mem_divisibleValueGroup) (good_on_chart_sLtPhi I U hU hsφ hs0)⟩

end BoundedCaseChoices

end Foliation.Curves.Local.BoundedCase
