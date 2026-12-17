import Foliation.Curves.Local.BoundedCase.SharedCaseFacts

universe u

namespace Foliation.Curves.Local.BoundedCase

open Derivations BoundedCase
open ThickTowers
open NormalModule

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem thresholdExponent_sub_mem_caseExponents_phiEqBound {c2 : ℕ} (G : Fin c2 → Ω) (pL0 : EReal) (rm C σ Ns s0 φ γT γ : ℝ) :
    Ns - γ ∈ caseExponents ExponentCase.phiEqBaseField G pL0 rm C σ Ns s0 φ γT γ := by
  unfold caseExponents
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp))

theorem rho_sub_mem_caseExponents_phiEqBound {c2 : ℕ} (G : Fin c2 → Ω) (pL0 : EReal) (rm C σ Ns s0 φ γT γ : ℝ) :
    rm - C - σ - γ ∈ caseExponents ExponentCase.phiEqBaseField G pL0 rm C σ Ns s0 φ γT γ := by
  unfold caseExponents
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp))

theorem addValReal_mem_caseExponents_phiEqBound {c2 : ℕ} (G : Fin c2 → Ω) (pL0 : EReal) (rm C σ Ns s0 φ γT γ : ℝ)
    (i : Fin c2) (hi : G i ≠ 0) : addValReal (G i) ∈ caseExponents ExponentCase.phiEqBaseField G pL0 rm C σ Ns s0 φ γT γ := by
  unfold caseExponents
  refine Finset.mem_union_right _ ?_
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨i, hi, rfl⟩

namespace BoundedCaseChoices

variable {D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)}

theorem phi_eq_zero_of_phiEqBound (U : BoundedCaseChoices K F D) (hU : U.IsGoodSetup) (hφL0 : ((U.adaptedTower.φ : ℝ) : EReal) = phiBaseField F D) :
    phiBaseField F D = 0 ∧ U.adaptedTower.φ = 0 := by
  rcases phiL0_eq_zero_or_top_of_isNormalised hU.isNormalised with h | h
  · refine ⟨h, ?_⟩
    rw [h] at hφL0
    exact_mod_cast hφL0
  · rw [h] at hφL0
    exact absurd hφL0 (EReal.coe_ne_top _)

theorem index_eq_zero_of_phiEqBound (I : DenseCaseInputs K F) (U : BoundedCaseChoices K F D) (hU : U.IsGoodSetup)
    (hφL0 : ((U.adaptedTower.φ : ℝ) : EReal) = phiBaseField F D) : U.adaptedTower.tieLength = 0 := by
  by_contra hi
  have hlt := U.adaptedTower.phi_lt_derivationOrderOn_below_tie 0 (Nat.pos_of_ne_zero hi)
  obtain ⟨hDD, hagree, hKhat⟩ := I.continuousExtensionOfBounded I.standing D hU.isStdDer hU.bddKa
  have h2 := I.phiBaseFieldEqInfFrameCoeffs I.standing (continuousExtension D) hDD (continuousExtension_ne_zero hU.isStdDer hagree) hKhat
  rw [frameCoeffsOfDerivation_continuousExtension_eq_frameCoeffs I.standing.2 hagree] at h2
  have h2' : derivationOrderOn (U.adaptedTower.tower.stageField F 0) (fun h => continuousExtension D h) = phiBaseField F D := h2
  rw [h2', ← hφL0] at hlt
  exact lt_irrefl _ hlt

def ThickConclusionPhiEqBound (U : BoundedCaseChoices K F D) (zd : BlockData Ω U.denseCard) (c0 : TowerChart F U.adaptedTower.tower) (γT : ℝ) : Prop :=
  γT = 0 ∧ ∃ Dsh : Derivation k (U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks) (U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks),
    (∀ h : U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks, (Dsh h : Ω) = U.denseData.sharpDerivationFn zd U.coeffValBound h) ∧ IsGoodLogDerivation c0 Dsh ∧
    ((∃ (l : Fin F.valueRank) (s : U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks), (s : Ω) = c0.monomial l ∧ (Dsh s : Ω) ≠ 0 ∧
          (Dsh s : Ω) / s ≠ 0 ∧ (Dsh s : Ω) / s ∈ c0.stageRing U.adaptedTower.tower.numBlocks ∧ ((Dsh s : Ω) / s)⁻¹ ∈ c0.stageRing U.adaptedTower.tower.numBlocks) ∨
       (∃ (j : Fin F.residueTrdeg) (s : U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks), (s : Ω) = F.residueCoord j ∧ (Dsh s : Ω) ≠ 0 ∧
          (Dsh s : Ω) ≠ 0 ∧ (Dsh s : Ω) ∈ c0.stageRing U.adaptedTower.tower.numBlocks ∧ ((Dsh s : Ω))⁻¹ ∈ c0.stageRing U.adaptedTower.tower.numBlocks))

theorem exists_thickConclusionPhiEqBound (I : DenseCaseInputs K F) (U : BoundedCaseChoices K F D) (hU : U.IsGoodSetup)
    (hφL0 : ((U.adaptedTower.φ : ℝ) : EReal) = phiBaseField F D) :
    ∀ M ∈ divisibleValueGroup K, U.thickThreshold < M → ∀ zd : BlockData Ω U.denseCard, IsBlockData K (U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks) U.denseBlock zd →
      zd.radius = U.rhoPattern M → ∀ Q : ℝ → RequirementRules U.adaptedTower.tower, (∀ γ, (Q γ).IsAdmissible F) → GammaOnlyAtLevelZero Q →
        ∃ (c0 : TowerChart F U.adaptedTower.tower) (γT : ℝ), c0.IsTowerChart ∧ (Q γT).Meets c0 ∧ U.ThickConclusionPhiEqBound zd c0 γT := by
  intro M hMg hM zd hzd hpat Q hQ hg
  obtain ⟨Dsh, hDsh, hphi⟩ := exists_sharpDerivation_of_pattern I hU hMg hM hzd hpat
  obtain ⟨R, hR, γ, -, -, -, -, hmeet, ⟨V, hV, hgood⟩, hcase0, -⟩ :=
    I.existsGoodChartOfAdaptedTower I.standing (continuousExtension D) U.adaptedTower hU.isAdapted Dsh hphi 1 one_pos Q hQ hg
  obtain ⟨rfl, hunit⟩ := hcase0 (index_eq_zero_of_phiEqBound I U hU hφL0)
  have hVD : V = Dsh := by
    refine Derivation.ext fun h => Subtype.ext ?_
    rw [hV h, neg_zero, xpow_zero_eq_one I.standing.2, one_mul]
  exact ⟨R, 0, hR, hmeet, rfl, Dsh, hDsh, hVD ▸ hgood, hunit⟩

theorem good_on_chart_phiEqBound (I : DenseCaseInputs K F) (U : BoundedCaseChoices K F D) (hU : U.IsGoodSetup)
    (hφL0 : ((U.adaptedTower.φ : ℝ) : EReal) = phiBaseField F D) (hs0 : U.patternStep = 0)
    (M : ℝ) (hMg : M ∈ divisibleValueGroup K) (hM : U.caseThreshold < M) (zd : BlockData Ω U.denseCard)
    (hzd : IsBlockData K (U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks) U.denseBlock zd) (hpat : zd.radius = U.rhoPattern M)
    (c : TowerChart F (U.adaptedTower.tower.snoc U.denseBlock)) (γT : ℝ) (hc : c.IsTowerChart) (hcl : c.lastBlockData = zd)
    (hown : (U.caseRules ExponentCase.phiEqBaseField (fun _ => 0) zd γT).Meets c.restrict) (hTC : U.ThickConclusionPhiEqBound zd c.restrict γT)
    (htop : (↑U.topLevelRequirements : Set Ω) ⊆ c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks) :
    ∃ θ : Derivation k ((U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks)
        ((U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks),
      (∀ h : (U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks,
        (θ h : Ω) = F.valuePow (-(0 : ℝ)) * derivationToFun D (h : Ω)) ∧ IsGoodLogDerivation c θ := by

  classical
  obtain ⟨hL0, hφ0⟩ := phi_eq_zero_of_phiEqBound U hU hφL0
  have hF := I.standing.2
  have hn := hU.denseCard_pos
  have LF := localChartFacts_of_meets I hU ExponentCase.phiEqBaseField (fun _ => 0) hMg hM hzd hpat hc hcl γT hown htop
  have hcf := LF.caseChartProperties
  obtain ⟨-, Dsh, hDsh, hgood, -⟩ := hTC
  have hT' : (U.adaptedTower.tower.snoc U.denseBlock).IsBlockTower F := hU.isC4Tower.2.2.2.2.2.1
  have htopF : (U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks = algClosureInCompletion K := hU.isC4Tower.2.2.2.2.2.2
  have hc0 : c.restrict.IsTowerChart := ((TowerChart.isChart_snoc_iff c).1 hc).1
  have hRf : U.flatChart.IsTowerChart := hU.isStandard.flatChart_isChart
  have ft := topLevelRegularity_of_isChart I.c1L7 hT' c hc
  have hRL : ∀ x ∈ c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks, x ∈ (U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks :=
    fun x hx => (ft.subset_normLeOneIn hx).1
  have hR0 : ∀ x ∈ c.stageRing 0, x ∈ c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks := fun x hx => monotone_R c (Nat.zero_le _) hx
  have hRR := restr_R_subset_snoc_R I.standing I.c1L10 hT' hc
  have hle := topField_le_snoc_topField (F := F) U.adaptedTower.tower U.denseBlock
  have hmax : ∀ x ∈ normLtOneInSubalgebra (c.stageRing 0), x ∈ normLtOneInSubalgebra (c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks) := fun x hx => ⟨hR0 _ hx.1, hx.2⟩

  have hMC1 : 0 < M - lossBound U.denseCard U.patternStep U.coeffValBound U.flatEtaReal := by
    have h1 : U.caseThreshold < M := hM
    unfold caseThreshold at h1
    unfold lossBound
    simp only [hs0, abs_zero, mul_zero, add_zero] at h1 ⊢
    have := le_abs_self U.coeffValBound; have := le_abs_self U.flatEtaReal; have := abs_nonneg U.evalBound
    have := abs_nonneg U.adaptedTower.φ
    linarith
  set NS := U.denseData.thresholdExponent M U.patternStep U.coeffValBound (U.denseData.thickExponentDefect c) with hNS
  have hNSpos : 0 < NS := lt_of_lt_of_le hMC1 LF.le_nStarOfChart
  have hρM : U.denseData.minDenseExponent zd = M := by
    obtain ⟨l, hl⟩ := U.exists_rhoMin_eq_rho hn zd
    rw [hl, hpat]; simp [rhoPattern, hs0]
  have he3 : U.denseData.minDenseExponent zd - U.coeffValBound - U.denseData.thickExponentDefect c = NS + U.coeffValBound := by
    rw [hNS]; unfold DenseBlockData.thresholdExponent; rw [hρM, hs0, abs_zero]; ring
  have hCg : U.coeffValBound ∈ divisibleValueGroup K := hU.isCBound.1
  have hC0 : 0 ≤ U.coeffValBound := hU.isCBound.2.1
  have hσg : U.denseData.thickExponentDefect c ∈ divisibleValueGroup K :=
    Submodule.sum_mem _ fun p _ => sub_mem (hc0.isBlockData p.1 p.2).2.1 (hRf.isBlockData p.1 p.2).2.1
  have hNSg : NS ∈ divisibleValueGroup K := by
    rw [hNS]; unfold DenseBlockData.thresholdExponent
    refine sub_mem (sub_mem (sub_mem hMg ?_) ?_) hσg
    · have := NormalModule.natCast_mul_mem_divisibleValueGroup (NormalModule.abs_mem_divisibleValueGroup hU.patternStep_mem_divisibleValueGroup) (2 * U.denseData.trdeg)
      simpa [mul_assoc] using this
    · have := NormalModule.natCast_mul_mem_divisibleValueGroup hCg 2; simpa using this
  have hown' : (rulesOfLists U.adaptedTower.tower F (U.ringRequirements zd) (U.residueRequirements zd) (U.latticeRequirements zd 0) (U.positiveExponentRequirements ExponentCase.phiEqBaseField zd γT 0)).Meets
      c.restrict := hown
  have hCLat : U.coeffValBound ∈ c.lattice := rulesOfLists_meets_mem_lattice hown' (U.mem_latticeRequirements_of_mem_constants zd _ _ (by simp)) hCg
  have hNSLat : NS ∈ c.lattice := hcf.thresholdExponent_mem_Lat
  have he3g : U.denseData.minDenseExponent zd - U.coeffValBound - U.denseData.thickExponentDefect c ∈ divisibleValueGroup K := by rw [he3]; exact add_mem hNSg hCg
  have he3Lat : U.denseData.minDenseExponent zd - U.coeffValBound - U.denseData.thickExponentDefect c ∈ c.lattice := by rw [he3]; exact add_mem hNSLat hCLat
  have he3pos : 0 < U.denseData.minDenseExponent zd - U.coeffValBound - U.denseData.thickExponentDefect c := by rw [he3]; linarith

  have hxN : F.valuePow NS ∈ normLtOneInSubalgebra (c.stageRing 0) := by
    have := hcf.xpow_mem_normLtOneInSubalgebra_of_mem_caseExponents (NS - 0) (thresholdExponent_sub_mem_caseExponents_phiEqBound _ _ _ _ _ _ _ _ _ _) (by simpa using hNSg)
      (by simpa using hNSpos)
    simpa using this
  have hxE : F.valuePow (U.denseData.minDenseExponent zd - U.coeffValBound - U.denseData.thickExponentDefect c) ∈ normLtOneInSubalgebra (c.stageRing 0) := by
    have := hcf.xpow_mem_normLtOneInSubalgebra_of_mem_caseExponents (U.denseData.minDenseExponent zd - U.coeffValBound - U.denseData.thickExponentDefect c - 0) (rho_sub_mem_caseExponents_phiEqBound _ _ _ _ _ _ _ _ _ _)
      (by simpa using he3g) (by simpa using he3pos)
    simpa using this
  have hmg : 0 < finMin U.denseCard hn (U.zDataMargin zd) := by
    unfold finMin; exact (Finset.lt_inf'_iff _).2 fun q _ => LF.margin_pos q
  have hGpos : ∀ i, U.scaledGCoeff zd i ≠ 0 → 0 < addValReal (U.scaledGCoeff zd i) := by
    intro i hG0
    have hb := LF.le_nu_scaledGCoeff hn i
    have hMC1' := hMC1
    rw [hφ0, hs0, min_self, zero_add] at hb
    rw [hs0] at hMC1'
    exact lt_addValReal_of_coe_lt_nu hG0 (lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 (lt_min hmg hMC1')) hb)
  have hxG : ∀ i, U.scaledGCoeff zd i ≠ 0 → F.valuePow (addValReal (U.scaledGCoeff zd i)) ∈ normLtOneInSubalgebra (c.stageRing 0) := by
    intro i hG0
    exact hcf.xpow_mem_normLtOneInSubalgebra_of_mem_caseExponents _ (addValReal_mem_caseExponents_phiEqBound _ _ _ _ _ _ _ _ _ _ i hG0) (I.c1D1.1 _ hG0) (hGpos i hG0)

  have hH0R : ∀ i q, U.scaledHCoeff zd i q - (if i = q then U.denseData.logDerivativeOfMonomial zd i else 0) ∈ c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks := by
    intro i q
    refine sub_mem (LF.scaledHCoeff_mem_chartRing i q) ?_
    split_ifs
    · exact LF.monomialLogDer_mem_chartRing_of_phiBaseField_eq_zero hL0 i
    · exact zero_mem _
  obtain ⟨H0, hH0v⟩ : ∃ H0 : Fin U.denseCard → Fin U.denseCard → (U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks,
      ∀ i q, (H0 i q : Ω) = U.scaledHCoeff zd i q - (if i = q then U.denseData.logDerivativeOfMonomial zd i else 0) :=
    ⟨fun i q => ⟨_, hRL _ (hH0R i q)⟩, fun _ _ => rfl⟩
  obtain ⟨gG, hgG⟩ : ∃ g : Fin U.denseCard → (U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks,
      ∀ i, U.scaledGCoeff zd i ≠ 0 → (g i : Ω) = F.valuePow (addValReal (U.scaledGCoeff zd i)) :=
    ⟨fun i => if h : U.scaledGCoeff zd i = 0 then 0 else ⟨_, hRL _ (hR0 _ (hxG i h).1)⟩,
      fun i h => by dsimp only; rw [dif_neg h]⟩
  have huR : ∀ i, U.scaledGCoeff zd i ≠ 0 →
      F.valuePow (-addValReal (U.scaledGCoeff zd i)) * U.scaledGCoeff zd i ∈ c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks := fun i h =>
    hRR _ (LF.scaledGCoeff_monomialUnit i h).2.2.1
  obtain ⟨uG, huG⟩ : ∃ u : Fin U.denseCard → (U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks,
      ∀ i, (u i : Ω) ∈ c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks ∧
        (U.scaledGCoeff zd i ≠ 0 → (u i : Ω) = F.valuePow (-addValReal (U.scaledGCoeff zd i)) * U.scaledGCoeff zd i) :=
    ⟨fun i => if h : U.scaledGCoeff zd i = 0 then 0 else ⟨_, hRL _ (huR i h)⟩, fun i => by
      dsimp only
      by_cases h : U.scaledGCoeff zd i = 0
      · rw [dif_pos h]; exact ⟨zero_mem _, fun h' => absurd h h'⟩
      · rw [dif_neg h]; exact ⟨huR i h, fun _ => rfl⟩⟩
  obtain ⟨gN, hgN⟩ : ∃ g : (U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks, (g : Ω) = F.valuePow NS :=
    ⟨⟨_, hRL _ (hR0 _ hxN.1)⟩, rfl⟩
  obtain ⟨rN, hrN⟩ : ∃ r : Fin U.denseCard → (U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks, ∀ i, (r i : Ω) =
      F.valuePow (-NS) * (derivationToFun D (c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock i)) - (U.scaledGCoeff zd i + F.valuePow U.patternStep *
        ∑ q, U.scaledHCoeff zd i q * c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock q) - U.denseData.logDerivativeOfMonomial zd i * c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock i))) :=
    ⟨fun i => ⟨_, hRL _ (LF.derivation_newCoord_congr i)⟩, fun _ => rfl⟩
  obtain ⟨gE, hgE⟩ : ∃ g : (U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks,
      (g : Ω) = F.valuePow (U.denseData.minDenseExponent zd - U.coeffValBound - U.denseData.thickExponentDefect c) :=
    ⟨⟨_, hRL _ (hR0 _ hxE.1)⟩, rfl⟩
  obtain ⟨θerr, hθL, hθ1, hθ2⟩ := exists_errorDerivation I hU hcf.admissible

  let bz : Fin U.denseCard → Derivation k ((U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks)
      ((U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks) := fun i => c.basisDerivation (.inr (.inr (U.adaptedTower.tower.lastIdx U.denseBlock i)))
  let s1 : Finset (Fin U.denseCard) := Finset.univ.filter (fun i => U.scaledGCoeff zd i ≠ 0)
  obtain ⟨θ, hθdef⟩ : ∃ θ : Derivation k ((U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks)
      ((U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks), θ = derivationExtendKillingAdjoined c Dsh + linearAdjoinedCoordDerivation c H0 +
        ∑ i ∈ s1, gG i • (uG i • bz i) + ∑ i, gN • (rN i • bz i) + gE • θerr := ⟨_, rfl⟩
  refine ⟨θ, ?_, ?_⟩

  · have hval := eq_smul_of_agree_on_base_and_adjoined I.standing I.c1L10 hT' hc htopF D (g := 1) (one_mem _) θ ?_ ?_
    · intro h; rw [hval h, neg_zero, xpow_zero_eq_one hF]
    · intro s hs
      have hz0 : ∀ l, derivationToFun (bz l) s = 0 := fun l => basisDerivation_lastIdx_eq_zero_of_mem_base I.standing I.c1L10 hT' hc l hs
      rw [hθdef]
      simp only [derivationToFun_add, derivationToFun_sum, derivationToFun_smul, derivationExtendKillingAdjoined_apply_baseField I.standing I.c1L10 hT' hc Dsh hs,
        linearAdjoinedCoordDerivation_apply_baseField I.standing I.c1L10 hT' hc H0 hs, hz0, mul_zero, Finset.sum_const_zero, add_zero]
      rw [hgE, hθ1 s hs, derivationToFun_apply_of_mem _ hs, hDsh]
      ring
    · intro q
      have hq : ∀ l, derivationToFun (bz l) (c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock q)) = if l = q then 1 else 0 :=
        fun l => basisDerivation_lastIdx_apply_u_lastIdx I.standing I.c1L10 hT' hc l q
      have hS1 : ∑ i ∈ s1, (gG i : Ω) * ((uG i : Ω) * (if i = q then 1 else 0)) = U.scaledGCoeff zd q := by
        simp only [mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq']
        by_cases h : U.scaledGCoeff zd q = 0
        · rw [if_neg (by simp [s1, h])]; exact h.symm
        · rw [if_pos (by simp [s1, h]), hgG q h, (huG q).2 h, ← mul_assoc,
            NormalModule.xpow_mul_xpow_neg hF (I.c1D1.1 _ h), one_mul]
      have hS2 : ∑ i, (gN : Ω) * ((rN i : Ω) * (if i = q then 1 else 0)) = (gN : Ω) * (rN q : Ω) := by
        simp only [mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq']
        simp
      rw [hθdef]
      simp only [derivationToFun_add, derivationToFun_sum, derivationToFun_smul, hq, derivationExtendKillingAdjoined_apply_adjoinedCoord I.standing I.c1L10 hT' hc Dsh q,
        linearAdjoinedCoordDerivation_apply_adjoinedCoord I.standing I.c1L10 hT' hc H0 q, hθ2 q]
      rw [hS1, hS2, hgN, hrN q, ← mul_assoc, NormalModule.xpow_mul_xpow_neg hF hNSg, one_mul, hs0,
        xpow_zero_eq_one hF]
      simp only [hH0v, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
      ring
  · have hX : IsGoodLogDerivation c (derivationExtendKillingAdjoined c Dsh + linearAdjoinedCoordDerivation c H0) :=
      isGoodLogDerivation_extend_add_linear I.standing I.c1L10 hT' hc I.c1L7 Dsh hgood.1 H0 (fun i q => by rw [hH0v]; exact hH0R i q)
        (Or.inl hgood.2)
    have hbz : ∀ i, bz i ∈ c.logDerivations := fun i => basisDerivation_mem_Lam I.c1L10 hT' c hc _
    have h1 := isGoodLogDerivation_add_perturbation_sum I.c1L12 hT' hc s1 hX gG (fun i => uG i • bz i)
      (fun i _ => smul_mem_Lam c (uG i) (huG i).1 (hbz i))
      (fun i hi => ⟨addValReal (U.scaledGCoeff zd i), (LF.scaledGCoeff_monomialUnit i (Finset.mem_filter.1 hi).2).2.1,
        hgG i (Finset.mem_filter.1 hi).2, by
          rw [hgG i (Finset.mem_filter.1 hi).2]; exact hmax _ (hxG i (Finset.mem_filter.1 hi).2)⟩)
    have h2 := isGoodLogDerivation_add_perturbation_sum I.c1L12 hT' hc Finset.univ h1 (fun _ => gN) (fun i => rN i • bz i)
      (fun i _ => smul_mem_Lam c (rN i) (by rw [hrN]; exact LF.derivation_newCoord_congr i) (hbz i))
      (fun i _ => ⟨NS, hNSLat, hgN, by rw [hgN]; exact hmax _ hxN⟩)
    rw [hθdef]
    exact isGoodLogDerivation_add_perturbation I.c1L12 hT' hc h2 hθL ⟨_, he3Lat, hgE, by rw [hgE]; exact hmax _ hxE⟩

theorem denseCase_phiEqBound (I : DenseCaseInputs K F) (U : BoundedCaseChoices K F D) (hU : U.IsGoodSetup)
    (hφL0 : ((U.adaptedTower.φ : ℝ) : EReal) = phiBaseField F D) (hφs : ((U.adaptedTower.φ : ℝ) : EReal) ≤ newtonSlopeOfCoeffs U.α)
    (hs0 : U.patternStep = 0) :
    Nonempty (DenseCase K F D U.adaptedTower.tower U.denseBlock) :=
  ⟨denseCaseOfParts I U hU ExponentCase.phiEqBaseField (fun _ => 0) U.ThickConclusionPhiEqBound (fun _ _ _ => 0) (exists_thickConclusionPhiEqBound I U hU hφL0)
    (fun _ _ _ _ _ => zero_mem _)
    (fun M hMg hM zd hzd hpat c γT hc hcl hown hTC htop =>
      ⟨zero_mem _, good_on_chart_phiEqBound I U hU hφL0 hs0 M hMg hM zd hzd hpat c γT hc hcl hown hTC htop⟩)⟩

end BoundedCaseChoices

end Foliation.Curves.Local.BoundedCase
