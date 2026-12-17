import Foliation.Curves.Local.BoundedCase.SharedCaseFacts

universe u

namespace Foliation.Curves.Local.BoundedCase

open Derivations BoundedCase
open ThickTowers
open NormalModule

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

section DeltaSums
variable {T : BlockTower Ω} {n : ℕ} {z : Fin n → Ω}

theorem sum_smul_basisDerivation_adjoined_apply_baseField (h : IsStandardFramedSetup K F) (h10 : ChartDerivationLatticeBasis K F) (hT' : (T.snoc z).IsBlockTower F)
    {c : TowerChart F (T.snoc z)} (hc : c.IsTowerChart) (s : Finset (Fin n))
    (g a : Fin n → (T.snoc z).stageField F (T.snoc z).numBlocks) {x : Ω} (hx : x ∈ T.stageField F T.numBlocks) :
    derivationToFun (∑ i ∈ s, g i • (a i • c.basisDerivation (.inr (.inr (T.lastIdx z i))))) x = 0 := by
  rw [derivationToFun_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [derivationToFun_smul, derivationToFun_smul, basisDerivation_lastIdx_eq_zero_of_mem_base h h10 hT' hc i hx, mul_zero, mul_zero]

theorem sum_smul_basisDerivation_adjoined_apply_adjoinedCoord (h : IsStandardFramedSetup K F) (h10 : ChartDerivationLatticeBasis K F) (hT' : (T.snoc z).IsBlockTower F)
    {c : TowerChart F (T.snoc z)} (hc : c.IsTowerChart) (s : Finset (Fin n))
    (g a : Fin n → (T.snoc z).stageField F (T.snoc z).numBlocks) (q : Fin n) :
    derivationToFun (∑ i ∈ s, g i • (a i • c.basisDerivation (.inr (.inr (T.lastIdx z i))))) (c.normalizedCoord (T.lastIdx z q)) =
      if q ∈ s then (g q : Ω) * (a q : Ω) else 0 := by
  classical
  rw [derivationToFun_sum]
  have : ∀ i ∈ s, derivationToFun (g i • (a i • c.basisDerivation (.inr (.inr (T.lastIdx z i))))) (c.normalizedCoord (T.lastIdx z q)) =
      if i = q then (g i : Ω) * (a i : Ω) else 0 := by
    intro i _
    rw [derivationToFun_smul, derivationToFun_smul, basisDerivation_lastIdx_apply_u_lastIdx h h10 hT' hc i q]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']

end DeltaSums

namespace BoundedCaseChoices

variable {D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)}

noncomputable def minMargin (U : BoundedCaseChoices K F D) (zd : BlockData Ω U.denseCard) : ℝ := by
  classical exact
  if h : 1 ≤ U.denseCard then (if 0 < finMin U.denseCard h (U.zDataMargin zd) then finMin U.denseCard h (U.zDataMargin zd) else 1) else 1

noncomputable def stepWidth (U : BoundedCaseChoices K F D) (zd : BlockData Ω U.denseCard) : ℝ :=
  min (U.patternStep - U.adaptedTower.φ) (min (U.minMargin zd) 1)

theorem minMargin_pos (U : BoundedCaseChoices K F D) (zd : BlockData Ω U.denseCard) : 0 < U.minMargin zd := by
  unfold minMargin
  split_ifs with h1 h2
  · exact h2
  · exact one_pos
  · exact one_pos

theorem stepWidth_pos (U : BoundedCaseChoices K F D) (zd : BlockData Ω U.denseCard) (hs0 : U.adaptedTower.φ < U.patternStep) : 0 < U.stepWidth zd := by
  unfold stepWidth
  exact lt_min (by linarith) (lt_min (U.minMargin_pos zd) one_pos)

theorem minMargin_eq_finMin (U : BoundedCaseChoices K F D) (zd : BlockData Ω U.denseCard) (hn : 1 ≤ U.denseCard) (hpos : ∀ q, 0 < U.zDataMargin zd q) :
    U.minMargin zd = finMin U.denseCard hn (U.zDataMargin zd) := by
  have hm : 0 < finMin U.denseCard hn (U.zDataMargin zd) := (Finset.lt_inf'_iff _).mpr fun q _ => hpos q
  unfold minMargin
  rw [dif_pos hn, if_pos hm]

def ThickConclusionPhiLtS (U : BoundedCaseChoices K F D) (zd : BlockData Ω U.denseCard) (c0 : TowerChart F U.adaptedTower.tower) (γT : ℝ) : Prop :=
  γT ∈ divisibleValueGroup K ∧ γT ∈ c0.lattice ∧ U.adaptedTower.φ ≤ γT ∧ γT < U.adaptedTower.φ + U.stepWidth zd ∧
    ∃ V : Derivation k (U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks) (U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks),
      (∀ h : U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks, (V h : Ω) = F.valuePow (-γT) * U.denseData.sharpDerivationFn zd U.coeffValBound h) ∧ IsGoodLogDerivation c0 V

theorem exists_thickConclusionPhiLtS (I : DenseCaseInputs K F) (U : BoundedCaseChoices K F D) (hU : U.IsGoodSetup) (hs0 : U.adaptedTower.φ < U.patternStep) :
    ∀ M ∈ divisibleValueGroup K, U.thickThreshold < M → ∀ zd : BlockData Ω U.denseCard, IsBlockData K (U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks) U.denseBlock zd →
      zd.radius = U.rhoPattern M → ∀ Q : ℝ → RequirementRules U.adaptedTower.tower, (∀ γ, (Q γ).IsAdmissible F) → GammaOnlyAtLevelZero Q →
        ∃ (c0 : TowerChart F U.adaptedTower.tower) (γT : ℝ), c0.IsTowerChart ∧ (Q γT).Meets c0 ∧ U.ThickConclusionPhiLtS zd c0 γT := by
  intro M hMg hM zd hzd hpat Q hQ hg
  obtain ⟨Dsh, hDsh, hphi⟩ := exists_sharpDerivation_of_pattern (U := U) I hU hMg hM hzd hpat
  obtain ⟨R, hR, γ, hγg, hγL, hγ1, hγ2, hQR, ⟨V, hV, hVg⟩, -, -⟩ :=
    I.existsGoodChartOfAdaptedTower I.standing (continuousExtension D) U.adaptedTower hU.isAdapted Dsh hphi (U.stepWidth zd) (U.stepWidth_pos zd hs0) Q hQ hg
  exact ⟨R, γ, hR, hQR, hγg, hγL, hγ1, hγ2, V, fun h => by rw [hV h, hDsh h], hVg⟩

end BoundedCaseChoices

end Foliation.Curves.Local.BoundedCase

namespace Foliation.Curves.Local.BoundedCase

open Derivations BoundedCase
open ThickTowers
open NormalModule

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

noncomputable def coeToFieldOrZero (L : IntermediateField k Ω) (x : Ω) : L := by
  classical exact if h : x ∈ L then ⟨x, h⟩ else 0

theorem coeToFieldOrZero_val {L : IntermediateField k Ω} {x : Ω} (h : x ∈ L) : (coeToFieldOrZero L x : Ω) = x := by
  classical
  unfold coeToFieldOrZero; rw [dif_pos h]

namespace BoundedCaseChoices

variable {D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)}

abbrev IsPerturbationTerm {T' : BlockTower Ω} (c : TowerChart F T') (g : T'.stageField F T'.numBlocks)
    (W : Derivation k (T'.stageField F T'.numBlocks) (T'.stageField F T'.numBlocks)) : Prop :=
  W ∈ c.logDerivations ∧ ∃ N ∈ c.lattice, (g : Ω) = F.valuePow N ∧ (g : Ω) ∈ normLtOneInSubalgebra (c.stageRing T'.numBlocks)

theorem good_xpow_neg_gamma_on_chart_phiLtS (I : DenseCaseInputs K F) (U : BoundedCaseChoices K F D) (hU : U.IsGoodSetup) (hs0 : U.adaptedTower.φ < U.patternStep)
    (hs0L : (U.patternStep : EReal) ≤ phiBaseField F D) {M : ℝ} (hMg : M ∈ divisibleValueGroup K) (hM : U.caseThreshold < M)
    {zd : BlockData Ω U.denseCard} (hzd : IsBlockData K (U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks) U.denseBlock zd) (hpat : zd.radius = U.rhoPattern M)
    {c : TowerChart F (U.adaptedTower.tower.snoc U.denseBlock)} (hc : c.IsTowerChart) (hcl : c.lastBlockData = zd) {γ : ℝ}
    (hown : (U.caseRules .exponentAbovePhi id zd γ).Meets c.restrict) (htop : (↑U.topLevelRequirements : Set Ω) ⊆ c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks)
    (hγg : γ ∈ divisibleValueGroup K) (hγL : γ ∈ c.lattice) (hγ2 : γ < U.adaptedTower.φ + U.stepWidth zd)
    (V : Derivation k (U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks) (U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks))
    (hV : ∀ h : U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks, (V h : Ω) = F.valuePow (-γ) * U.denseData.sharpDerivationFn zd U.coeffValBound h) :
    ∃ (sG : Finset (Fin U.denseCard)) (g1 g2 g3 : Fin U.denseCard → ((U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks)) (W1 W2 W3 : Fin U.denseCard → Derivation k ((U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks) ((U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks))
      (gE : ((U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks)) (WE : Derivation k ((U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks) ((U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks)),
      (∀ i ∈ sG, IsPerturbationTerm c (g1 i) (W1 i)) ∧ (∀ i, IsPerturbationTerm c (g2 i) (W2 i)) ∧
      (∀ i, IsPerturbationTerm c (g3 i) (W3 i)) ∧ IsPerturbationTerm c gE WE ∧
      ∀ h : ((U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks), ((derivationExtendKillingAdjoined c V + ∑ i ∈ sG, g1 i • W1 i + ∑ i, g2 i • W2 i + ∑ i, g3 i • W3 i + gE • WE) h : Ω) =
        F.valuePow (-γ) * derivationToFun D (h : Ω) := by
  classical
  have LF := localChartFacts_of_meets (U := U) I hU .exponentAbovePhi id hMg hM hzd hpat hc hcl γ hown htop
  have cf := LF.caseChartProperties
  have hstd := I.standing
  have hF := I.standing.2
  have h10 := I.c1L10
  have h7 := I.c1L7
  have hn := hU.denseCard_pos
  have hT' : (U.adaptedTower.tower.snoc U.denseBlock).IsBlockTower F := hU.isC4Tower.2.2.2.2.2.1
  have htopF : (U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks = algClosureInCompletion K := hU.isC4Tower.2.2.2.2.2.2
  have hc0 : c.restrict.IsTowerChart := ((TowerChart.isChart_snoc_iff c).1 hc).1
  have ft := topLevelRegularity_of_isChart h7 hT' c hc

  have hKa : ∀ x, x ∈ algClosureInCompletion K → x ∈ (U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks := fun x hx => by
    rw [htopF]; exact hx
  have hRL : ∀ x ∈ c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks, x ∈ (U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks :=
    fun x hx => (ft.subset_normLeOneIn hx).1
  have hLJ : ∀ x ∈ U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks, x ∈ (U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks :=
    fun x hx => topField_le_snoc_topField (F := F) U.adaptedTower.tower U.denseBlock hx
  have hR0 : ∀ x ∈ c.stageRing 0, x ∈ c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks := fun x hx =>
    NormalModule.chart_R_mono c (Nat.zero_le _) hx
  have hRJ : ∀ x ∈ c.restrict.stageRing U.adaptedTower.tower.numBlocks, x ∈ c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks := restr_R_subset_snoc_R hstd h10 hT' hc
  have hxm : ∀ e, e ∈ divisibleValueGroup K → F.valuePow e ∈ (U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks :=
    fun e he => hKa _ (hF.valuePow_mem e he)
  have hζR : ∀ q, c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock q) ∈ c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks := fun q => u_mem_R_top c _
  have hb : ∀ e, c.basisDerivation e ∈ c.logDerivations := fun e => (h10 _ hT' c hc).2.1 e

  have hown' : (rulesOfLists U.adaptedTower.tower F (U.ringRequirements zd) (U.residueRequirements zd) (U.latticeRequirements zd (id γ)) (U.positiveExponentRequirements .exponentAbovePhi zd γ (id γ))).Meets
      c.restrict := hown
  have hE : ∀ e ∈ U.latticeRequirements zd (id γ) c.restrict.dataPairs, e ∈ divisibleValueGroup K → e ∈ c.lattice := fun e he hg =>
    rulesOfLists_meets_mem_lattice hown' he hg
  have hs0g : U.patternStep ∈ divisibleValueGroup K := hU.patternStep_mem_divisibleValueGroup
  have hCg : U.coeffValBound ∈ divisibleValueGroup K := hU.isCBound.1
  have hC0 : 0 ≤ U.coeffValBound := hU.isCBound.2.1
  have hρmin : U.denseData.minDenseExponent zd ∈ divisibleValueGroup K := by
    obtain ⟨l, hl⟩ := U.exists_rhoMin_eq_rho hn zd
    rw [hl]; exact (hzd l).2.1
  have hRf : U.flatChart.IsTowerChart := hU.isStandard.flatChart_isChart
  have hσg : U.denseData.thickExponentDefect c ∈ divisibleValueGroup K := by
    refine Submodule.sum_mem _ fun p _ => sub_mem ?_ ?_
    · exact (hc0.isBlockData p.1 p.2).2.1
    · exact (hRf.isBlockData p.1 p.2).2.1
  have hσd : U.rhoExcess c.restrict.dataPairs = U.denseData.thickExponentDefect c := rfl
  have h2C : 2 * U.coeffValBound ∈ divisibleValueGroup K := by
    have := NormalModule.natCast_mul_mem_divisibleValueGroup hCg 2; simpa using this
  have hNS : U.denseData.thresholdExponent M U.patternStep U.coeffValBound (U.denseData.thickExponentDefect c) = M - 2 * U.denseCard * |U.patternStep| - 2 * U.coeffValBound - U.denseData.thickExponentDefect c := rfl
  have hNg : U.denseData.thresholdExponent M U.patternStep U.coeffValBound (U.denseData.thickExponentDefect c) ∈ divisibleValueGroup K := by
    unfold DenseBlockData.thresholdExponent
    refine sub_mem (sub_mem (sub_mem hMg ?_) h2C) hσg
    have := NormalModule.natCast_mul_mem_divisibleValueGroup (NormalModule.abs_mem_divisibleValueGroup hs0g) (2 * U.denseData.trdeg)
    simpa [mul_assoc] using this
  have hs0L' : U.patternStep ∈ c.lattice := by
    have h1 : |U.patternStep| ∈ c.lattice := hE _ (U.mem_latticeRequirements_of_mem_constants zd _ _ (by simp)) (NormalModule.abs_mem_divisibleValueGroup hs0g)
    rcases abs_choice U.patternStep with h | h
    · rw [h] at h1; exact h1
    · rw [h] at h1; simpa using neg_mem h1
  have hρL : U.denseData.minDenseExponent zd ∈ c.lattice := hE _ (U.mem_latticeRequirements_of_mem_constants zd _ _ (by simp)) hρmin
  have hCL : U.coeffValBound ∈ c.lattice := hE _ (U.mem_latticeRequirements_of_mem_constants zd _ _ (by simp)) hCg
  have hσL : U.denseData.thickExponentDefect c ∈ c.lattice := by
    have h1 : U.evalBound - 2 * U.coeffValBound - U.denseData.thickExponentDefect c ∈ c.lattice := by
      rw [← hσd]
      refine hE _ (U.mem_latticeRequirements_of_mem_constants zd _ _ (by simp)) ?_
      rw [hσd]
      exact sub_mem (sub_mem hU.evalBound_mem_divisibleValueGroup h2C) hσg
    have h2 : U.evalBound - 2 * U.coeffValBound ∈ c.lattice := by
      refine sub_mem cf.evalBound_mem_lat ?_
      rw [two_mul]; exact add_mem hCL hCL
    have e : U.denseData.thickExponentDefect c = (U.evalBound - 2 * U.coeffValBound) - (U.evalBound - 2 * U.coeffValBound - U.denseData.thickExponentDefect c) := by ring
    rw [e]; exact sub_mem h2 h1
  have hNL : U.denseData.thresholdExponent M U.patternStep U.coeffValBound (U.denseData.thickExponentDefect c) ∈ c.lattice := cf.thresholdExponent_mem_Lat
  have hvG : ∀ i, addValReal (U.scaledGCoeff zd i) ∈ divisibleValueGroup K := by
    intro i
    by_cases h0 : U.scaledGCoeff zd i = 0
    · rw [h0]; simp [addValReal]
    · exact I.c1D1.1 _ h0

  have hthr : U.caseThreshold < M := hM
  unfold caseThreshold at hthr
  have ha1 := abs_nonneg U.evalBound
  have ha2 := le_abs_self U.coeffValBound
  have ha3 := le_abs_self U.flatEtaReal
  have ha4 := abs_nonneg U.patternStep
  have ha5 := le_abs_self U.adaptedTower.φ
  have ha6 := abs_nonneg U.coeffValBound
  have ha7 := abs_nonneg U.flatEtaReal
  have hnn : (0 : ℝ) ≤ U.denseCard := Nat.cast_nonneg _
  have hns : (0 : ℝ) ≤ (U.denseCard : ℝ) * |U.patternStep| := mul_nonneg hnn ha4
  have hρM := U.rhoPattern_lower_le_rhoMin hn hpat
  have hσ0 := cf.σ0
  have hσle := cf.σle
  have he0le1 : U.stepWidth zd ≤ 1 := le_trans (min_le_right _ _) (min_le_right _ _)
  have he0s : U.stepWidth zd ≤ U.patternStep - U.adaptedTower.φ := min_le_left _ _
  have he0m : U.stepWidth zd ≤ U.minMargin zd := le_trans (min_le_right _ _) (min_le_left _ _)
  have hγ1' : γ < U.adaptedTower.φ + 1 := by linarith
  have hγs : 0 < U.patternStep - γ := by linarith
  have hpE : 0 < U.denseData.minDenseExponent zd - U.coeffValBound - U.denseData.thickExponentDefect c - γ := by nlinarith
  have hpN : 0 < U.denseData.thresholdExponent M U.patternStep U.coeffValBound (U.denseData.thickExponentDefect c) - γ := by rw [hNS]; nlinarith
  have hpG : ∀ i, U.scaledGCoeff zd i ≠ 0 → 0 < addValReal (U.scaledGCoeff zd i) - γ := by
    intro i hG0
    have hb := LF.le_nu_scaledGCoeff hn i
    rw [nu_eq_neg_log_norm hG0] at hb
    have hb' := EReal.coe_le_coe_iff.mp hb
    have hmin : min U.adaptedTower.φ U.patternStep = U.adaptedTower.φ := min_eq_left hs0.le
    rw [hmin, ← U.minMargin_eq_finMin zd hn LF.margin_pos] at hb'
    have hC1 : lossBound U.denseCard U.patternStep U.coeffValBound U.flatEtaReal = 3 * U.coeffValBound + U.flatEtaReal + 2 * U.denseCard * |U.patternStep| := rfl
    rw [hC1] at hb'
    have h1 : γ < U.adaptedTower.φ + U.minMargin zd := by linarith
    have h2 : γ < M - (3 * U.coeffValBound + U.flatEtaReal + 2 * U.denseCard * |U.patternStep|) := by nlinarith
    have := lt_of_lt_of_le (lt_min h1 h2) hb'
    show 0 < addValReal (U.scaledGCoeff zd i) - γ
    unfold addValReal at this ⊢
    linarith

  have hep : ∀ e ∈ caseExponents .exponentAbovePhi (U.scaledGCoeff zd) (phiBaseField F D) (U.denseData.minDenseExponent zd) U.coeffValBound (U.denseData.thickExponentDefect c)
      (U.denseData.thresholdExponent M U.patternStep U.coeffValBound (U.denseData.thickExponentDefect c)) U.patternStep U.adaptedTower.φ γ (id γ), e ∈ divisibleValueGroup K → 0 < e →
      F.valuePow e ∈ normLtOneInSubalgebra (c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks) := by
    intro e he hg hp
    obtain ⟨h1, h2⟩ := cf.xpow_mem_normLtOneInSubalgebra_of_mem_caseExponents e he hg hp
    exact ⟨hR0 _ h1, h2⟩
  have hmemE : U.denseData.minDenseExponent zd - U.coeffValBound - U.denseData.thickExponentDefect c - γ ∈ caseExponents .exponentAbovePhi (U.scaledGCoeff zd) (phiBaseField F D)
      (U.denseData.minDenseExponent zd) U.coeffValBound (U.denseData.thickExponentDefect c) (U.denseData.thresholdExponent M U.patternStep U.coeffValBound (U.denseData.thickExponentDefect c)) U.patternStep U.adaptedTower.φ γ (id γ) := by
    simp [caseExponents]
  have hmemN : U.denseData.thresholdExponent M U.patternStep U.coeffValBound (U.denseData.thickExponentDefect c) - γ ∈ caseExponents .exponentAbovePhi (U.scaledGCoeff zd) (phiBaseField F D)
      (U.denseData.minDenseExponent zd) U.coeffValBound (U.denseData.thickExponentDefect c) (U.denseData.thresholdExponent M U.patternStep U.coeffValBound (U.denseData.thickExponentDefect c)) U.patternStep U.adaptedTower.φ γ (id γ) := by
    simp [caseExponents]
  have hmemS : U.patternStep - γ ∈ caseExponents .exponentAbovePhi (U.scaledGCoeff zd) (phiBaseField F D)
      (U.denseData.minDenseExponent zd) U.coeffValBound (U.denseData.thickExponentDefect c) (U.denseData.thresholdExponent M U.patternStep U.coeffValBound (U.denseData.thickExponentDefect c)) U.patternStep U.adaptedTower.φ γ (id γ) := by
    simp [caseExponents]
  have hmemG : ∀ i, U.scaledGCoeff zd i ≠ 0 → addValReal (U.scaledGCoeff zd i) - γ ∈ caseExponents .exponentAbovePhi (U.scaledGCoeff zd) (phiBaseField F D)
      (U.denseData.minDenseExponent zd) U.coeffValBound (U.denseData.thickExponentDefect c) (U.denseData.thresholdExponent M U.patternStep U.coeffValBound (U.denseData.thickExponentDefect c)) U.patternStep U.adaptedTower.φ γ (id γ) := by
    intro i hG0
    simp [caseExponents]
    right; right; right; right; left; exact ⟨i, hG0, rfl⟩
  have hvGL : ∀ i, U.scaledGCoeff zd i ≠ 0 → addValReal (U.scaledGCoeff zd i) ∈ c.lattice := fun i hG0 => (LF.scaledGCoeff_monomialUnit i hG0).2.1

  have hℓ : ∀ i, F.valuePow (-U.patternStep) * U.denseData.logDerivativeOfMonomial zd i ∈ c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks := by
    intro i
    rcases phiL0_eq_zero_or_top_of_isNormalised hU.isNormalised with h0 | hT0
    · have hs0n : U.patternStep ≤ 0 := by
        rw [h0] at hs0L; exact_mod_cast hs0L
      have e : -U.patternStep = |U.patternStep| := (abs_of_nonpos hs0n).symm
      rw [e]
      exact mul_mem (hR0 _ cf.xpow_abs_patternStep_mem_R) (LF.monomialLogDer_mem_chartRing_of_phiBaseField_eq_zero h0 i)
    · rw [LF.monomialLogDer_eq_zero_of_phiBaseField_eq_top hT0 i, mul_zero]; exact zero_mem _

  obtain ⟨θe, hθeL, hθe1, hθe2⟩ := exists_errorDerivation (U := U) I hU cf.admissible

  let L' := (U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks
  let b : Fin U.denseCard → Derivation k L' L' := fun i => c.basisDerivation (.inr (.inr (U.adaptedTower.tower.lastIdx U.denseBlock i)))
  let sG : Finset (Fin U.denseCard) := Finset.univ.filter (fun i => U.scaledGCoeff zd i ≠ 0)
  let gG : Fin U.denseCard → L' := fun i => coeToFieldOrZero L' (F.valuePow (addValReal (U.scaledGCoeff zd i) - γ))
  let aG : Fin U.denseCard → L' := fun i => coeToFieldOrZero L' (F.valuePow (-addValReal (U.scaledGCoeff zd i)) * U.scaledGCoeff zd i)
  let gH : Fin U.denseCard → L' := fun _ => coeToFieldOrZero L' (F.valuePow (U.patternStep - γ))
  let aH : Fin U.denseCard → L' := fun i => coeToFieldOrZero L'
    (∑ q, U.scaledHCoeff zd i q * c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock q) - F.valuePow (-U.patternStep) * U.denseData.logDerivativeOfMonomial zd i * c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock i))
  let gN : Fin U.denseCard → L' := fun _ => coeToFieldOrZero L' (F.valuePow (U.denseData.thresholdExponent M U.patternStep U.coeffValBound (U.denseData.thickExponentDefect c) - γ))
  let aN : Fin U.denseCard → L' := fun i => coeToFieldOrZero L' (F.valuePow (-(U.denseData.thresholdExponent M U.patternStep U.coeffValBound (U.denseData.thickExponentDefect c))) *
    (derivationToFun D (c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock i)) - (U.scaledGCoeff zd i + F.valuePow U.patternStep *
      ∑ q, U.scaledHCoeff zd i q * c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock q) - U.denseData.logDerivativeOfMonomial zd i * c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock i))))
  let gE : L' := coeToFieldOrZero L' (F.valuePow (U.denseData.minDenseExponent zd - U.coeffValBound - U.denseData.thickExponentDefect c - γ))

  have hgG : ∀ i, (gG i : Ω) = F.valuePow (addValReal (U.scaledGCoeff zd i) - γ) := fun i =>
    coeToFieldOrZero_val (hxm _ (sub_mem (hvG i) hγg))
  have haG : ∀ i, (aG i : Ω) = F.valuePow (-addValReal (U.scaledGCoeff zd i)) * U.scaledGCoeff zd i := fun i =>
    coeToFieldOrZero_val (mul_mem (hxm _ (neg_mem (hvG i))) (hLJ _ (LF.scaledGCoeff_mem_base i)))
  have hgH : ∀ i, (gH i : Ω) = F.valuePow (U.patternStep - γ) := fun _ => coeToFieldOrZero_val (hxm _ (sub_mem hs0g hγg))
  have haHR : ∀ i, ∑ q, U.scaledHCoeff zd i q * c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock q) -
      F.valuePow (-U.patternStep) * U.denseData.logDerivativeOfMonomial zd i * c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock i) ∈ c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks := fun i =>
    sub_mem (Subalgebra.sum_mem _ fun q _ => mul_mem (LF.scaledHCoeff_mem_chartRing i q) (hζR q)) (mul_mem (hℓ i) (hζR i))
  have haH : ∀ i, (aH i : Ω) = ∑ q, U.scaledHCoeff zd i q * c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock q) -
      F.valuePow (-U.patternStep) * U.denseData.logDerivativeOfMonomial zd i * c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock i) := fun i => coeToFieldOrZero_val (hRL _ (haHR i))
  have hgN : ∀ i, (gN i : Ω) = F.valuePow (U.denseData.thresholdExponent M U.patternStep U.coeffValBound (U.denseData.thickExponentDefect c) - γ) := fun _ =>
    coeToFieldOrZero_val (hxm _ (sub_mem hNg hγg))
  have haN : ∀ i, (aN i : Ω) = F.valuePow (-(U.denseData.thresholdExponent M U.patternStep U.coeffValBound (U.denseData.thickExponentDefect c))) *
      (derivationToFun D (c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock i)) - (U.scaledGCoeff zd i + F.valuePow U.patternStep *
        ∑ q, U.scaledHCoeff zd i q * c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock q) - U.denseData.logDerivativeOfMonomial zd i * c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock i))) :=
    fun i => coeToFieldOrZero_val (hRL _ (LF.derivation_newCoord_congr i))
  have hgEg : U.denseData.minDenseExponent zd - U.coeffValBound - U.denseData.thickExponentDefect c - γ ∈ divisibleValueGroup K :=
    sub_mem (sub_mem (sub_mem hρmin hCg) hσg) hγg
  have hgE : (gE : Ω) = F.valuePow (U.denseData.minDenseExponent zd - U.coeffValBound - U.denseData.thickExponentDefect c - γ) := coeToFieldOrZero_val (hxm _ hgEg)

  have key : ∀ a : L', ((derivationExtendKillingAdjoined c V + ∑ i ∈ sG, gG i • (aG i • b i) +
      ∑ i, gH i • (aH i • b i) + ∑ i, gN i • (aN i • b i) + gE • θe) a : Ω) = F.valuePow (-γ) * derivationToFun D (a : Ω) := by
    have hXγ : F.valuePow γ ≠ 0 := xpow_ne_zero_of_mem_divisibleValueGroup hF hγg
    have hXs : F.valuePow U.patternStep ≠ 0 := xpow_ne_zero_of_mem_divisibleValueGroup hF hs0g
    have hXN : F.valuePow (U.denseData.thresholdExponent M U.patternStep U.coeffValBound (U.denseData.thickExponentDefect c)) ≠ 0 := xpow_ne_zero_of_mem_divisibleValueGroup hF hNg
    refine eq_smul_of_agree_on_base_and_adjoined hstd h10 hT' hc htopF D (hF.valuePow_mem _ (neg_mem hγg)) _ ?_ ?_
    ·
      intro s hs
      simp only [derivationToFun_add, derivationToFun_smul]
      rw [derivationExtendKillingAdjoined_apply_baseField hstd h10 hT' hc V hs, sum_smul_basisDerivation_adjoined_apply_baseField hstd h10 hT' hc _ _ _ hs,
        sum_smul_basisDerivation_adjoined_apply_baseField hstd h10 hT' hc _ _ _ hs, sum_smul_basisDerivation_adjoined_apply_baseField hstd h10 hT' hc _ _ _ hs, hgE]
      have hV' : derivationToFun V s = F.valuePow (-γ) * U.denseData.sharpDerivationFn zd U.coeffValBound s := by
        rw [derivationToFun_apply_of_mem V hs, hV]
      have h1 := hθe1 s hs
      have e1 : F.valuePow (U.denseData.minDenseExponent zd - U.coeffValBound - U.denseData.thickExponentDefect c - γ) =
          F.valuePow (-γ) * F.valuePow (U.denseData.minDenseExponent zd - U.coeffValBound - U.denseData.thickExponentDefect c) := by
        rw [← xpow_add_of_mem_divisibleValueGroup hF (neg_mem hγg) (sub_mem (sub_mem hρmin hCg) hσg)]; ring_nf
      rw [hV', e1, mul_assoc, h1]
      ring
    ·
      intro q
      simp only [derivationToFun_add, derivationToFun_smul]
      rw [derivationExtendKillingAdjoined_apply_adjoinedCoord hstd h10 hT' hc V q, sum_smul_basisDerivation_adjoined_apply_adjoinedCoord hstd h10 hT' hc sG gG aG q,
        sum_smul_basisDerivation_adjoined_apply_adjoinedCoord hstd h10 hT' hc _ gH aH q, sum_smul_basisDerivation_adjoined_apply_adjoinedCoord hstd h10 hT' hc _ gN aN q, hθe2 q]
      simp only [Finset.mem_univ, if_true, mul_zero, add_zero, zero_add]
      rw [hgH q, haH q, hgN q, haN q, NormalModule.xpow_sub_of_mem_divisibleValueGroup hF hs0g hγg, NormalModule.xpow_neg_of_mem_divisibleValueGroup hF hs0g,
        NormalModule.xpow_sub_of_mem_divisibleValueGroup hF hNg hγg, NormalModule.xpow_neg_of_mem_divisibleValueGroup hF hNg, NormalModule.xpow_neg_of_mem_divisibleValueGroup hF hγg]
      by_cases hG0 : U.scaledGCoeff zd q = 0
      · have hq : q ∉ sG := by simp [sG, hG0]
        rw [if_neg hq, hG0]
        field_simp
        ring
      · have hq : q ∈ sG := by simp [sG, hG0]
        have hXG : F.valuePow (addValReal (U.scaledGCoeff zd q)) ≠ 0 := xpow_ne_zero_of_mem_divisibleValueGroup hF (hvG q)
        rw [if_pos hq, hgG q, haG q, NormalModule.xpow_sub_of_mem_divisibleValueGroup hF (hvG q) hγg, NormalModule.xpow_neg_of_mem_divisibleValueGroup hF (hvG q)]
        field_simp
        ring
  refine ⟨sG, gG, gH, gN, fun i => aG i • b i, fun i => aH i • b i, fun i => aN i • b i, gE, θe,
    fun i hi => ?_, fun i => ?_, fun i => ?_, ?_, fun a => ?_⟩
  · have hG0 : U.scaledGCoeff zd i ≠ 0 := (Finset.mem_filter.1 hi).2
    refine ⟨smul_mem_Lam c (aG i) (by rw [haG]; exact hRJ _ (LF.scaledGCoeff_monomialUnit i hG0).2.2.1) (hb _),
      addValReal (U.scaledGCoeff zd i) - γ, sub_mem (hvGL i hG0) hγL, hgG i, ?_⟩
    rw [hgG i]
    exact hep _ (hmemG i hG0) (sub_mem (hvG i) hγg) (hpG i hG0)
  · refine ⟨smul_mem_Lam c (aH i) (by rw [haH]; exact haHR i) (hb _), U.patternStep - γ, sub_mem hs0L' hγL, hgH i, ?_⟩
    rw [hgH i]
    exact hep _ hmemS (sub_mem hs0g hγg) hγs
  · refine ⟨smul_mem_Lam c (aN i) (by rw [haN]; exact LF.derivation_newCoord_congr i) (hb _),
      U.denseData.thresholdExponent M U.patternStep U.coeffValBound (U.denseData.thickExponentDefect c) - γ, sub_mem hNL hγL, hgN i, ?_⟩
    rw [hgN i]
    exact hep _ hmemN (sub_mem hNg hγg) hpN
  · refine ⟨hθeL, U.denseData.minDenseExponent zd - U.coeffValBound - U.denseData.thickExponentDefect c - γ, sub_mem (sub_mem (sub_mem hρL hCL) hσL) hγL, hgE, ?_⟩
    rw [hgE]
    exact hep _ hmemE hgEg hpE
  · exact key a

theorem good_on_chart_phiLtS (I : DenseCaseInputs K F) (U : BoundedCaseChoices K F D) (hU : U.IsGoodSetup) (hs0 : U.adaptedTower.φ < U.patternStep)
    (hs0L : (U.patternStep : EReal) ≤ phiBaseField F D) :
    ∀ M ∈ divisibleValueGroup K, U.caseThreshold < M → ∀ zd : BlockData Ω U.denseCard, IsBlockData K (U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks) U.denseBlock zd →
      zd.radius = U.rhoPattern M → ∀ (c : TowerChart F (U.adaptedTower.tower.snoc U.denseBlock)) (γT : ℝ), c.IsTowerChart → c.lastBlockData = zd →
      (U.caseRules .exponentAbovePhi id zd γT).Meets c.restrict → U.ThickConclusionPhiLtS zd c.restrict γT →
      (↑U.topLevelRequirements : Set Ω) ⊆ c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks →
      γT ∈ c.lattice ∧
        ∃ θ : Derivation k ((U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks) ((U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks),
          (∀ h : ((U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks), (θ h : Ω) = F.valuePow (-γT) * derivationToFun D (h : Ω)) ∧ IsGoodLogDerivation c θ := by
  classical
  intro M hMg hM zd hzd hpat c γ hc hcl hown hTC htop
  obtain ⟨hγg, hγL, -, hγ2, V, hV, hVg⟩ := hTC
  refine ⟨hγL, ?_⟩
  have hT' : (U.adaptedTower.tower.snoc U.denseBlock).IsBlockTower F := hU.isC4Tower.2.2.2.2.2.1
  obtain ⟨sG, g1, g2, g3, W1, W2, W3, gE, WE, p1, p2, p3, pE, hval⟩ :=
    good_xpow_neg_gamma_on_chart_phiLtS I U hU hs0 hs0L hMg hM hzd hpat hc hcl hown htop hγg hγL hγ2 V hV
  refine ⟨_, hval, ?_⟩
  have g0 : IsGoodLogDerivation c (derivationExtendKillingAdjoined c V + linearAdjoinedCoordDerivation c (fun _ _ => 0)) :=
    isGoodLogDerivation_extend_add_linear I.standing I.c1L10 hT' hc I.c1L7 V hVg.1 (fun _ _ => 0) (fun _ _ => by simp) (Or.inl hVg.2)
  have hz0 : linearAdjoinedCoordDerivation c (fun _ _ => (0 : (U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks)) = 0 := by
    unfold linearAdjoinedCoordDerivation
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finset.sum_eq_zero (fun q _ => zero_mul _), zero_smul]
  rw [hz0, add_zero] at g0
  have q1 := isGoodLogDerivation_add_perturbation_sum I.c1L12 hT' hc sG g0 g1 W1 (fun i hi => (p1 i hi).1) (fun i hi => (p1 i hi).2)
  have q2 := isGoodLogDerivation_add_perturbation_sum I.c1L12 hT' hc Finset.univ q1 g2 W2 (fun i _ => (p2 i).1) (fun i _ => (p2 i).2)
  have q3 := isGoodLogDerivation_add_perturbation_sum I.c1L12 hT' hc Finset.univ q2 g3 W3 (fun i _ => (p3 i).1) (fun i _ => (p3 i).2)
  exact isGoodLogDerivation_add_perturbation I.c1L12 hT' hc q3 pE.1 pE.2

end BoundedCaseChoices

end Foliation.Curves.Local.BoundedCase

namespace Foliation.Curves.Local.BoundedCase

open Derivations BoundedCase
open ThickTowers
open NormalModule

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

namespace BoundedCaseChoices

variable {D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)}

theorem denseCase_phiLtS (I : DenseCaseInputs K F) (U : BoundedCaseChoices K F D) (hU : U.IsGoodSetup)
    (hφs : ((U.adaptedTower.φ : ℝ) : EReal) < newtonSlopeOfCoeffs U.α) (hφL0 : ((U.adaptedTower.φ : ℝ) : EReal) < phiBaseField F D)
    (hs0 : U.adaptedTower.φ < U.patternStep) (hs0L : (U.patternStep : EReal) ≤ phiBaseField F D) :
    Nonempty (DenseCase K F D U.adaptedTower.tower U.denseBlock) :=
  ⟨denseCaseOfParts I U hU .exponentAbovePhi id U.ThickConclusionPhiLtS (fun _ _ γT => γT) (exists_thickConclusionPhiLtS I U hU hs0)
    (fun _ _ _ _ h => h.1) (good_on_chart_phiLtS I U hU hs0 hs0L)⟩

end BoundedCaseChoices

end Foliation.Curves.Local.BoundedCase
