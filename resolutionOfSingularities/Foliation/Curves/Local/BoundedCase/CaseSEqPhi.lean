import Foliation.Curves.Local.BoundedCase.SharedCaseFacts
import Foliation.Curves.Local.BoundedCase.GoodChartBoundedAlgebraicTop

universe u

namespace Foliation.Curves.Local.BoundedCase

open Derivations BoundedCase
open ThickTowers
open NormalModule

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

noncomputable def castToFieldOrZero (L : IntermediateField k Ω) (a : Ω) : L := by
  classical exact if h : a ∈ L then ⟨a, h⟩ else 0

theorem castToFieldOrZero_val {L : IntermediateField k Ω} {a : Ω} (h : a ∈ L) :
    (castToFieldOrZero L a : Ω) = a := by
  classical
  unfold castToFieldOrZero; rw [dif_pos h]

theorem matrix_pow_entry_mem_subfield (S : IntermediateField k Ω) {n : ℕ} (A : Matrix (Fin n) (Fin n) Ω)
    (hA : ∀ i q, A i q ∈ S) (N : ℕ) : ∀ i q, (A ^ N) i q ∈ S := by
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
    exact sum_mem fun j _ => mul_mem (ih i j) (hA j q)

section List
variable {c2 : ℕ} {G : Fin c2 → Ω} {pL0 : EReal} {rm C σ Ns s0 φ γT γ : ℝ}

theorem rho_sub_mem_caseExponents_sEqPhi : rm - C - σ - γ ∈ caseExponents .exponentEqPhi G pL0 rm C σ Ns s0 φ γT γ := by
  simp [caseExponents]

theorem thresholdExponent_sub_mem_caseExponents_sEqPhi : Ns - γ ∈ caseExponents .exponentEqPhi G pL0 rm C σ Ns s0 φ γT γ := by
  simp [caseExponents]

theorem addValReal_sub_patternStep_mem_caseExponents_sEqPhi (i : Fin c2) (hi : G i ≠ 0) :
    addValReal (G i) - s0 ∈ caseExponents .exponentEqPhi G pL0 rm C σ Ns s0 φ γT γ := by
  classical
  simp only [caseExponents, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact Or.inr (Or.inl (Or.inl ⟨i, hi, rfl⟩))

theorem phiL0_sub_patternStep_mem_caseExponents_sEqPhi (h : pL0 ≠ ⊤) :
    pL0.toReal - s0 ∈ caseExponents .exponentEqPhi G pL0 rm C σ Ns s0 φ γT γ := by
  classical
  simp only [caseExponents, Finset.mem_union]
  refine Or.inr (Or.inl (Or.inr ?_))
  rw [if_pos h]; exact Finset.mem_singleton_self _

theorem gammaT_sub_phi_mem_caseExponents_sEqPhi (h : φ < γT) :
    γT - φ ∈ caseExponents .exponentEqPhi G pL0 rm C σ Ns s0 φ γT γ := by
  classical
  simp only [caseExponents, Finset.mem_union]
  refine Or.inr (Or.inr ?_)
  rw [if_pos h]; exact Finset.mem_singleton_self _

end List

section Zsum
variable {T : BlockTower Ω} {n : ℕ} {z : Fin n → Ω}

noncomputable def monomialWeightedPartialDerivSum (c : TowerChart F (T.snoc z)) {ι : Type*} [Fintype ι] (e : ι → ℝ)
    (w : ι → Ω) (idx : ι → Fin n) :
    Derivation k ((T.snoc z).stageField F (T.snoc z).numBlocks) ((T.snoc z).stageField F (T.snoc z).numBlocks) :=
  ∑ i, castToFieldOrZero ((T.snoc z).stageField F (T.snoc z).numBlocks) (F.valuePow (e i)) •
    (castToFieldOrZero ((T.snoc z).stageField F (T.snoc z).numBlocks) (w i) • c.basisDerivation (.inr (.inr (T.lastIdx z (idx i)))))

variable (h : IsStandardFramedSetup K F) (h10 : ChartDerivationLatticeBasis K F) (hT' : (T.snoc z).IsBlockTower F)
  {c : TowerChart F (T.snoc z)} (hc : c.IsTowerChart)
include h h10 hT' hc

theorem monomialWeightedPartialDerivSum_apply_baseField {ι : Type*} [Fintype ι] (e : ι → ℝ) (w : ι → Ω) (idx : ι → Fin n)
    {s : Ω} (hs : s ∈ T.stageField F T.numBlocks) : derivationToFun (monomialWeightedPartialDerivSum c e w idx) s = 0 := by
  unfold monomialWeightedPartialDerivSum
  rw [derivationToFun_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [derivationToFun_smul, derivationToFun_smul, basisDerivation_lastIdx_eq_zero_of_mem_base h h10 hT' hc (idx i) hs, mul_zero, mul_zero]

theorem monomialWeightedPartialDerivSum_apply_adjoinedCoord {ι : Type*} [Fintype ι] (e : ι → ℝ) (w : ι → Ω) (idx : ι → Fin n)
    (he : ∀ i, F.valuePow (e i) ∈ (T.snoc z).stageField F (T.snoc z).numBlocks)
    (hw : ∀ i, w i ∈ (T.snoc z).stageField F (T.snoc z).numBlocks) (j : Fin n) :
    derivationToFun (monomialWeightedPartialDerivSum c e w idx) (c.normalizedCoord (T.lastIdx z j)) =
      ∑ i, if idx i = j then F.valuePow (e i) * w i else 0 := by
  unfold monomialWeightedPartialDerivSum
  rw [derivationToFun_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [derivationToFun_smul, derivationToFun_smul, basisDerivation_lastIdx_apply_u_lastIdx h h10 hT' hc (idx i) j, castToFieldOrZero_val (he i),
    castToFieldOrZero_val (hw i)]
  split_ifs <;> ring

theorem isGoodLogDerivation_add_monomialWeightedPartialDerivSum (h7 : ChartRingsRegularHenselisation K F) (h12 : ChartGoodPerturbationInvariance K F) {ι : Type*} [Fintype ι] (e : ι → ℝ)
    (w : ι → Ω) (idx : ι → Fin n)
    {X : Derivation k ((T.snoc z).stageField F (T.snoc z).numBlocks) ((T.snoc z).stageField F (T.snoc z).numBlocks)}
    (hX : IsGoodLogDerivation c X) (he : ∀ i, e i ∈ c.lattice ∧ F.valuePow (e i) ∈ normLtOneInSubalgebra (c.stageRing (T.snoc z).numBlocks))
    (hw : ∀ i, w i ∈ c.stageRing (T.snoc z).numBlocks) : IsGoodLogDerivation c (X + monomialWeightedPartialDerivSum c e w idx) := by
  have ft := topLevelRegularity_of_isChart h7 hT' c hc
  unfold monomialWeightedPartialDerivSum
  refine isGoodLogDerivation_add_perturbation_sum h12 hT' hc Finset.univ hX _ _ (fun i _ => ?_) (fun i _ => ?_)
  · refine smul_mem_Lam c _ ?_ (basisDerivation_mem_Lam h10 hT' c hc _)
    rw [castToFieldOrZero_val (ft.subset_normLeOneIn (hw i)).1]; exact hw i
  · refine ⟨e i, (he i).1, castToFieldOrZero_val (ft.subset_normLeOneIn (he i).2.1).1, ?_⟩
    rw [castToFieldOrZero_val (ft.subset_normLeOneIn (he i).2.1).1]; exact (he i).2

end Zsum

namespace BoundedCaseChoices

variable {D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)}

def ThickConclusionSEqPhi (U : BoundedCaseChoices K F D) (zd : BlockData Ω U.denseCard) (c0 : TowerChart F U.adaptedTower.tower) (γT : ℝ) : Prop :=
  γT ∈ divisibleValueGroup K ∧ U.adaptedTower.φ ≤ γT ∧ γT < U.adaptedTower.φ + 1 ∧
    ∃ V : Derivation k (U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks) (U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks),
      (∀ h : U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks, (V h : Ω) = F.valuePow (-γT) * U.denseData.sharpDerivationFn zd U.coeffValBound (h : Ω)) ∧ IsGoodLogDerivation c0 V

theorem exists_thickConclusionSEqPhi (I : DenseCaseInputs K F) (U : BoundedCaseChoices K F D) (hU : U.IsGoodSetup) :
    ∀ M ∈ divisibleValueGroup K, U.thickThreshold < M → ∀ zd : BlockData Ω U.denseCard, IsBlockData K (U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks) U.denseBlock zd →
      zd.radius = U.rhoPattern M → ∀ Q : ℝ → RequirementRules U.adaptedTower.tower, (∀ γ, (Q γ).IsAdmissible F) → GammaOnlyAtLevelZero Q →
        ∃ (c0 : TowerChart F U.adaptedTower.tower) (γT : ℝ), c0.IsTowerChart ∧ (Q γT).Meets c0 ∧ U.ThickConclusionSEqPhi zd c0 γT := by
  intro M hMg hM zd hzd hpat Q hQ hg
  obtain ⟨Dsh, hDsh, hphi⟩ := exists_sharpDerivation_of_pattern I hU hMg hM hzd hpat
  obtain ⟨R, hR, γ, hγg, -, hγ1, hγ2, hQR, ⟨V, hV, hVg⟩, -, -⟩ :=
    I.existsGoodChartOfAdaptedTower I.standing (continuousExtension D) U.adaptedTower hU.isAdapted Dsh hphi 1 one_pos Q hQ hg
  refine ⟨R, γ, hR, hQR, hγg, hγ1, hγ2, V, fun h => ?_, hVg⟩
  rw [hV h, hDsh h]

theorem good_on_chart_sEqPhi (I : DenseCaseInputs K F) (U : BoundedCaseChoices K F D) (hU : U.IsGoodSetup)
    (hsφ : newtonSlopeOfCoeffs U.α = ((U.adaptedTower.φ : ℝ) : EReal)) (hφL0 : ((U.adaptedTower.φ : ℝ) : EReal) < phiBaseField F D)
    (hs0 : U.patternStep = U.adaptedTower.φ) (M : ℝ) (hMg : M ∈ divisibleValueGroup K) (hM : U.caseThreshold < M) (zd : BlockData Ω U.denseCard)
    (hzd : IsBlockData K (U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks) U.denseBlock zd) (hpat : zd.radius = U.rhoPattern M)
    (c : TowerChart F (U.adaptedTower.tower.snoc U.denseBlock)) (γT : ℝ) (hc : c.IsTowerChart) (hcl : c.lastBlockData = zd)
    (hown : (U.caseRules .exponentEqPhi (fun _ => U.adaptedTower.φ) zd γT).Meets c.restrict) (hTC : U.ThickConclusionSEqPhi zd c.restrict γT)
    (htop : (↑U.topLevelRequirements : Set Ω) ⊆ c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks) :
    U.adaptedTower.φ ∈ c.lattice ∧
      ∃ θ : Derivation k ((U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks)
          ((U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks),
        (∀ h : (U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks,
          (θ h : Ω) = F.valuePow (-U.adaptedTower.φ) * derivationToFun D (h : Ω)) ∧ IsGoodLogDerivation c θ := by
  classical
  obtain ⟨hγTg, hγT1, hγT2, V, hV, hVg⟩ := hTC
  have hF : F.IsMonomialFrame := I.standing.2
  have hn := hU.denseCard_pos
  have hU1 : 1 ≤ U.denseCard := hn
  have hT : U.adaptedTower.tower.IsBlockTower F := hU.isC4Tower.1.1
  have hT' : (U.adaptedTower.tower.snoc U.denseBlock).IsBlockTower F := hU.isC4Tower.2.2.2.2.2.1
  have htopF : (U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks = algClosureInCompletion K := hU.isC4Tower.2.2.2.2.2.2
  have hc0 : c.restrict.IsTowerChart := ((TowerChart.isChart_snoc_iff c).1 hc).1
  have LF := localChartFacts_of_meets I hU .exponentEqPhi (fun _ => U.adaptedTower.φ) hMg hM hzd hpat hc hcl γT hown htop
  have cf := LF.caseChartProperties
  have ft := topLevelRegularity_of_isChart I.c1L7 hT' c hc

  have hLatle : c.lattice ≤ (divisibleValueGroup K).toAddSubgroup :=
    (AddSubgroup.closure_le _).2 (by rintro _ ⟨i, rfl⟩; exact hc.isBaseChart.exponent_mem i)
  have hLatG : ∀ e ∈ c.lattice, e ∈ divisibleValueGroup K := fun e he => hLatle he
  have hxL' : ∀ γ ∈ divisibleValueGroup K, F.valuePow γ ∈ (U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks := fun γ hγ =>
    (I.c1Basic.2.2.2.1 _ hT' 0 _ (Nat.zero_le _)).1 (I.c1Basic.1 γ hγ)
  have hxLJ : ∀ γ ∈ divisibleValueGroup K, F.valuePow γ ∈ U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks := fun γ hγ =>
    (I.c1Basic.2.2.2.1 _ hT 0 _ (Nat.zero_le _)).1 (I.c1Basic.1 γ hγ)
  have hRL' : ∀ x ∈ c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks, x ∈ (U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks :=
    fun x hx => (ft.subset_normLeOneIn hx).1
  have hup : ∀ x, x ∈ normLtOneInSubalgebra (c.stageRing 0) → x ∈ normLtOneInSubalgebra (c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks) := fun x hx =>
    ⟨monotone_R c (Nat.zero_le _) hx.1, hx.2⟩
  have hRJ' : ∀ x ∈ c.restrict.stageRing U.adaptedTower.tower.numBlocks, x ∈ c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks :=
    restr_R_subset_snoc_R I.standing I.c1L10 hT' hc
  have hζR : ∀ q, c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock q) ∈ c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks := fun q => u_mem_R_top c _
  have hmono : ∀ {e : ℝ}, e ∈ divisibleValueGroup K → 0 < e → F.valuePow e ∈ c.stageRing 0 → F.valuePow e ∈ normLtOneInSubalgebra (c.stageRing 0) :=
    fun he hpos hR => ⟨hR, by
      rw [norm_xpow_eq_exp hF he]; rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)⟩

  have hφg : U.adaptedTower.φ ∈ divisibleValueGroup K := hs0 ▸ hU.patternStep_mem_divisibleValueGroup
  have hφL : U.adaptedTower.φ ∈ c.lattice := cf.gam_mem_Lat hφg
  have hown' : (rulesOfLists U.adaptedTower.tower F (U.ringRequirements zd) (U.residueRequirements zd) (U.latticeRequirements zd U.adaptedTower.φ)
      (U.positiveExponentRequirements .exponentEqPhi zd γT U.adaptedTower.φ)).Meets c.restrict := hown
  have hCg : U.coeffValBound ∈ divisibleValueGroup K := hU.isCBound.1
  have hC0 : 0 ≤ U.coeffValBound := hU.isCBound.2.1
  have hCL : U.coeffValBound ∈ c.lattice := rulesOfLists_meets_mem_lattice hown' (U.mem_latticeRequirements_of_mem_constants zd _ _ (by simp)) hCg
  have hσg : U.denseData.thickExponentDefect c ∈ divisibleValueGroup K := by
    refine Submodule.sum_mem _ fun p _ => sub_mem ?_ ?_
    · exact (hc0.isBlockData p.1 p.2).2.1
    · exact (hU.isStandard.flatChart_isChart.isBlockData p.1 p.2).2.1
  have h2C : 2 * U.coeffValBound ∈ c.lattice := by rw [two_mul]; exact add_mem hCL hCL
  have h2Cg : 2 * U.coeffValBound ∈ divisibleValueGroup K := by rw [two_mul]; exact add_mem hCg hCg
  have hXL : U.evalBound - 2 * U.coeffValBound - U.rhoExcess c.restrict.dataPairs ∈ c.lattice :=
    rulesOfLists_meets_mem_lattice hown' (U.mem_latticeRequirements_of_mem_constants zd _ _ (by simp)) (sub_mem (sub_mem hU.evalBound_mem_divisibleValueGroup h2Cg) hσg)
  have hσL : U.denseData.thickExponentDefect c ∈ c.lattice := by
    have e : U.denseData.thickExponentDefect c = U.evalBound - 2 * U.coeffValBound - (U.evalBound - 2 * U.coeffValBound - U.rhoExcess c.restrict.dataPairs) := by
      show U.denseData.thickExponentDefect c = U.evalBound - 2 * U.coeffValBound - (U.evalBound - 2 * U.coeffValBound - U.denseData.thickExponentDefect c); ring
    rw [e]; exact sub_mem (sub_mem cf.evalBound_mem_lat h2C) hXL
  have hρL : U.denseData.minDenseExponent zd ∈ c.lattice := cf.admissible.minDenseExponent_mem_lat
  have hρg := hLatG _ hρL
  have hNL := cf.thresholdExponent_mem_Lat
  have hNg := hLatG _ hNL

  have hthr := hM
  unfold caseThreshold at hthr
  have hρM := U.rhoPattern_lower_le_rhoMin hn hpat
  have hNS := LF.le_nStarOfChart
  have hσle := cf.σle
  have hσ0 := cf.σ0
  have habs1 := abs_nonneg U.evalBound
  have habs4 := abs_nonneg U.patternStep
  have hCa := le_abs_self U.coeffValBound
  have hea := le_abs_self U.flatEtaReal
  have hφa := le_abs_self U.adaptedTower.φ
  have hns : 0 ≤ (U.denseCard : ℝ) * |U.patternStep| := mul_nonneg (Nat.cast_nonneg _) habs4
  have hexp : 4 * ((U.denseCard : ℝ) + 1) * |U.patternStep| = 4 * ((U.denseCard : ℝ) * |U.patternStep|) + 4 * |U.patternStep| := by ring
  have hM1 : U.adaptedTower.φ < M - lossBound U.denseCard U.patternStep U.coeffValBound U.flatEtaReal := by
    unfold lossBound; linarith
  have he1pos : 0 < U.denseData.minDenseExponent zd - U.coeffValBound - U.denseData.thickExponentDefect c - U.adaptedTower.φ := by linarith
  have hNpos : 0 < U.denseData.thresholdExponent M U.patternStep U.coeffValBound (U.denseData.thickExponentDefect c) - U.adaptedTower.φ := by linarith

  have he1g : U.denseData.minDenseExponent zd - U.coeffValBound - U.denseData.thickExponentDefect c - U.adaptedTower.φ ∈ divisibleValueGroup K :=
    sub_mem (sub_mem (sub_mem hρg hCg) hσg) hφg
  have he1L : U.denseData.minDenseExponent zd - U.coeffValBound - U.denseData.thickExponentDefect c - U.adaptedTower.φ ∈ c.lattice :=
    sub_mem (sub_mem (sub_mem hρL hCL) hσL) hφL
  have he1m : F.valuePow (U.denseData.minDenseExponent zd - U.coeffValBound - U.denseData.thickExponentDefect c - U.adaptedTower.φ) ∈ normLtOneInSubalgebra (c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks) :=
    hup _ (cf.xpow_mem_normLtOneInSubalgebra_of_mem_caseExponents _ rho_sub_mem_caseExponents_sEqPhi he1g he1pos)

  have hzero : ∃ e w, e ∈ c.lattice ∧ F.valuePow e ∈ normLtOneInSubalgebra (c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks) ∧
      w ∈ c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks ∧ F.valuePow e * w = 0 :=
    ⟨_, 0, he1L, he1m, zero_mem _, mul_zero _⟩

  have hmg : 0 < finMin U.denseCard hU1 (U.zDataMargin zd) := (Finset.lt_inf'_iff _).mpr fun q _ => LF.margin_pos q
  have hGφ : ∀ i, U.scaledGCoeff zd i ≠ 0 → U.adaptedTower.φ < addValReal (U.scaledGCoeff zd i) := by
    intro i hG0
    refine lt_addValReal_of_coe_lt_nu hG0 (lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr ?_) (LF.le_nu_scaledGCoeff hU1 i))
    have hmin : min U.adaptedTower.φ U.patternStep = U.adaptedTower.φ := by rw [hs0, min_self]
    rw [hmin]
    exact lt_min (by linarith) hM1
  have hGex : ∀ i, ∃ e w, e ∈ c.lattice ∧ F.valuePow e ∈ normLtOneInSubalgebra (c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks) ∧
      w ∈ c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks ∧ F.valuePow e * w = F.valuePow (-U.adaptedTower.φ) * U.scaledGCoeff zd i := by
    intro i
    by_cases hG0 : U.scaledGCoeff zd i = 0
    · rw [hG0, mul_zero]; exact hzero
    · obtain ⟨-, hvL, hw1, -, -⟩ := LF.scaledGCoeff_monomialUnit i hG0
      have hvg := hLatG _ hvL
      have hpos : 0 < addValReal (U.scaledGCoeff zd i) - U.patternStep := by rw [hs0]; exact sub_pos.2 (hGφ i hG0)
      have hm := cf.xpow_mem_normLtOneInSubalgebra_of_mem_caseExponents _ (addValReal_sub_patternStep_mem_caseExponents_sEqPhi i hG0) (sub_mem hvg hU.patternStep_mem_divisibleValueGroup) hpos
      rw [hs0] at hm
      refine ⟨_, _, sub_mem hvL hφL, hup _ hm, hRJ' _ hw1, ?_⟩
      rw [← mul_assoc, ← xpow_add_of_mem_divisibleValueGroup hF (sub_mem hvg hφg) (neg_mem hvg)]
      rw [show addValReal (U.scaledGCoeff zd i) - U.adaptedTower.φ + -addValReal (U.scaledGCoeff zd i) = -U.adaptedTower.φ by ring]

  have hHex : ∀ p : Fin U.denseCard × Fin U.denseCard, ∃ e w, e ∈ c.lattice ∧
      F.valuePow e ∈ normLtOneInSubalgebra (c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks) ∧ w ∈ c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks ∧
      F.valuePow e * w = (U.scaledHCoeff zd p.1 p.2 - U.residueHMatrix zd p.1 p.2) * c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock p.2) := by
    intro p
    rcases LF.scaledHCoeff_sub_residue_monomialUnit p.1 p.2 with h0 | ⟨hpos, -, hvL, hw1, -, hx⟩
    · rw [h0, zero_mul]; exact hzero
    · have hvg := hLatG _ hvL
      have hx' : F.valuePow (addValReal (U.scaledHCoeff zd p.1 p.2 - U.residueHMatrix zd p.1 p.2)) ∈ c.stageRing 0 := by
        rw [← c.restrict_R_of_le 0 (Nat.zero_le _), ← abs_of_pos hpos]; exact hx
      refine ⟨_, _, hvL, hup _ (hmono hvg hpos hx'), mul_mem (hRJ' _ hw1) (hζR p.2), ?_⟩
      have e1 : F.valuePow (addValReal (U.scaledHCoeff zd p.1 p.2 - U.residueHMatrix zd p.1 p.2)) *
          F.valuePow (-addValReal (U.scaledHCoeff zd p.1 p.2 - U.residueHMatrix zd p.1 p.2)) = 1 := by
        rw [← xpow_add_of_mem_divisibleValueGroup hF hvg (neg_mem hvg), add_neg_cancel, NormalModule.xpow_zero_eq_one hF]
      linear_combination (U.scaledHCoeff zd p.1 p.2 - U.residueHMatrix zd p.1 p.2) * c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock p.2) * e1

  have hLex : ∀ i, ∃ e w, e ∈ c.lattice ∧ F.valuePow e ∈ normLtOneInSubalgebra (c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks) ∧
      w ∈ c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks ∧
      F.valuePow e * w = -(F.valuePow (-U.adaptedTower.φ) * (U.denseData.logDerivativeOfMonomial zd i * c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock i))) := by
    intro i
    by_cases hl : U.denseData.logDerivativeOfMonomial zd i = 0
    · rw [hl, zero_mul, mul_zero, neg_zero]; exact hzero
    · have h0 : phiBaseField F D = 0 :=
        (phiL0_eq_zero_or_top_of_isNormalised hU.isNormalised).resolve_right (fun ht => hl (LF.monomialLogDer_eq_zero_of_phiBaseField_eq_top ht i))
      have hφneg : U.adaptedTower.φ < 0 := by rw [h0] at hφL0; exact_mod_cast hφL0
      have hne : phiBaseField F D ≠ ⊤ := by rw [h0]; exact EReal.zero_ne_top
      have hval : (phiBaseField F D).toReal - U.patternStep = -U.adaptedTower.φ := by rw [h0, hs0]; simp
      have hm := cf.xpow_mem_normLtOneInSubalgebra_of_mem_caseExponents _ (phiL0_sub_patternStep_mem_caseExponents_sEqPhi hne) (by rw [hval]; exact neg_mem hφg)
        (by rw [hval]; linarith)
      rw [hval] at hm
      refine ⟨_, _, neg_mem hφL, hup _ hm, neg_mem (mul_mem (LF.monomialLogDer_mem_chartRing_of_phiBaseField_eq_zero h0 i) (hζR i)), by ring⟩

  have hEm : F.valuePow (U.denseData.thresholdExponent M U.patternStep U.coeffValBound (U.denseData.thickExponentDefect c) - U.adaptedTower.φ) ∈
      normLtOneInSubalgebra (c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks) :=
    hup _ (cf.xpow_mem_normLtOneInSubalgebra_of_mem_caseExponents _ thresholdExponent_sub_mem_caseExponents_sEqPhi (sub_mem hNg hφg) hNpos)
  have hEex : ∀ i, ∃ e w, e ∈ c.lattice ∧ F.valuePow e ∈ normLtOneInSubalgebra (c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks) ∧
      w ∈ c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks ∧
      F.valuePow e * w = F.valuePow (U.denseData.thresholdExponent M U.patternStep U.coeffValBound (U.denseData.thickExponentDefect c) - U.adaptedTower.φ) *
        (F.valuePow (-(U.denseData.thresholdExponent M U.patternStep U.coeffValBound (U.denseData.thickExponentDefect c))) * (derivationToFun D (c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock i)) -
          (U.scaledGCoeff zd i + F.valuePow U.patternStep * ∑ q, U.scaledHCoeff zd i q * c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock q) -
            U.denseData.logDerivativeOfMonomial zd i * c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock i)))) :=
    fun i => ⟨_, _, sub_mem hNL hφL, hEm, LF.derivation_newCoord_congr i, rfl⟩
  choose eG wG hGe1 hGe2 hGw hGv using hGex
  choose eH wH hHe1 hHe2 hHw hHv using hHex
  choose eL wL hLe1 hLe2 hLw hLv using hLex
  choose eE wE hEe1 hEe2 hEw hEv using hEex

  have hγφg : γT - U.adaptedTower.φ ∈ divisibleValueGroup K := sub_mem hγTg hφg
  have hx1R : F.valuePow (γT - U.adaptedTower.φ) ∈ c.restrict.stageRing U.adaptedTower.tower.numBlocks := by
    have h0 : F.valuePow (γT - U.adaptedTower.φ) ∈ c.stageRing 0 := by
      rcases hγT1.lt_or_eq with hlt | heq
      · exact (cf.xpow_mem_normLtOneInSubalgebra_of_mem_caseExponents _ (gammaT_sub_phi_mem_caseExponents_sEqPhi hlt) hγφg (sub_pos.2 hlt)).1
      · rw [← heq, sub_self, xpow_zero_eq_one hF]; exact one_mem _
    rw [← c.restrict_R_of_le 0 (Nat.zero_le _)] at h0
    exact monotone_R c.restrict (Nat.zero_le _) h0
  set V1 := castToFieldOrZero (U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks) (F.valuePow (γT - U.adaptedTower.φ)) • V with hV1def
  have hV1 : V1 ∈ c.restrict.logDerivations :=
    smul_mem_Lam c.restrict _ (by rw [castToFieldOrZero_val (hxLJ _ hγφg)]; exact hx1R) hVg.1

  have hHbR : ∀ i q, U.residueHMatrix zd i q ∈ c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks := fun i q => ft.kap_subset (LF.residueHMatrix_mem_residueFields i q).1
  set H0 : Fin U.denseCard → Fin U.denseCard → (U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks :=
    fun i q => castToFieldOrZero _ (U.residueHMatrix zd i q) with hH0def
  have hH0v : ∀ i q, (H0 i q : Ω) = U.residueHMatrix zd i q := fun i q => castToFieldOrZero_val (hRL' _ (hHbR i q))
  have hH0R : ∀ i q, (H0 i q : Ω) ∈ c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks := fun i q => by
    rw [hH0v]; exact hHbR i q
  have hnil : ¬ IsNilpotent (U.residueHMatrix zd) := LF.not_isNilpotent_residueHMatrix_iff.2 (by rw [hsφ, hs0])
  have hgood : ∀ N : ℕ, ∃ i q, ¬ ‖((Matrix.of fun i q => (H0 i q : Ω)) ^ N) i q‖ < 1 := by
    intro N
    have hmat : (Matrix.of fun i q => (H0 i q : Ω)) = U.residueHMatrix zd := by
      ext i q; rw [Matrix.of_apply, hH0v]
    rw [hmat]
    have hne : U.residueHMatrix zd ^ N ≠ 0 := fun h0 => hnil ⟨N, h0⟩
    obtain ⟨i, q, hiq⟩ : ∃ i q, (U.residueHMatrix zd ^ N) i q ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hne (Matrix.ext fun i q => by rw [hcon i q, Matrix.zero_apply])
    refine ⟨i, q, ?_⟩
    rw [I.c1L1.1 _ (matrix_pow_entry_mem_subfield (residueCoordAlgClosure F) _ (fun i q => (LF.residueHMatrix_mem_residueFields i q).2) N i q) hiq]
    exact lt_irrefl 1

  obtain ⟨θerr, hθL, hθ1, hθ2⟩ := exists_errorDerivation I hU cf.admissible
  set gE1 := castToFieldOrZero ((U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks)
    (F.valuePow (U.denseData.minDenseExponent zd - U.coeffValBound - U.denseData.thickExponentDefect c - U.adaptedTower.φ)) with hgE1
  have hgE1v : (gE1 : Ω) = F.valuePow (U.denseData.minDenseExponent zd - U.coeffValBound - U.denseData.thickExponentDefect c - U.adaptedTower.φ) :=
    castToFieldOrZero_val (hRL' _ he1m.1)

  have g0 := isGoodLogDerivation_extend_add_linear I.standing I.c1L10 hT' hc I.c1L7 V1 hV1 H0 hH0R (Or.inr hgood)
  have g1 : IsGoodLogDerivation c (derivationExtendKillingAdjoined c V1 + linearAdjoinedCoordDerivation c H0 + gE1 • θerr) :=
    isGoodLogDerivation_add_perturbation I.c1L12 hT' hc g0 hθL ⟨_, he1L, hgE1v, by rw [hgE1v]; exact he1m⟩
  have g2 := isGoodLogDerivation_add_monomialWeightedPartialDerivSum I.standing I.c1L10 hT' hc I.c1L7 I.c1L12 eG wG id g1
    (fun i => ⟨hGe1 i, hGe2 i⟩) hGw
  have g3 := isGoodLogDerivation_add_monomialWeightedPartialDerivSum I.standing I.c1L10 hT' hc I.c1L7 I.c1L12 eH wH Prod.fst g2
    (fun i => ⟨hHe1 i, hHe2 i⟩) hHw
  have g4 := isGoodLogDerivation_add_monomialWeightedPartialDerivSum I.standing I.c1L10 hT' hc I.c1L7 I.c1L12 eL wL id g3
    (fun i => ⟨hLe1 i, hLe2 i⟩) hLw
  have g5 := isGoodLogDerivation_add_monomialWeightedPartialDerivSum I.standing I.c1L10 hT' hc I.c1L7 I.c1L12 eE wE id g4
    (fun i => ⟨hEe1 i, hEe2 i⟩) hEw
  refine ⟨hφL, _, ?_, g5⟩

  refine eq_smul_of_agree_on_base_and_adjoined I.standing I.c1L10 hT' hc htopF D (hF.valuePow_mem _ (neg_mem hφg)) _
    (fun s hs => ?_) (fun j => ?_)
  · simp only [derivationToFun_add, derivationToFun_smul]
    rw [derivationExtendKillingAdjoined_apply_baseField I.standing I.c1L10 hT' hc V1 hs, linearAdjoinedCoordDerivation_apply_baseField I.standing I.c1L10 hT' hc H0 hs,
      monomialWeightedPartialDerivSum_apply_baseField I.standing I.c1L10 hT' hc eG wG id hs, monomialWeightedPartialDerivSum_apply_baseField I.standing I.c1L10 hT' hc eH wH Prod.fst hs,
      monomialWeightedPartialDerivSum_apply_baseField I.standing I.c1L10 hT' hc eL wL id hs, monomialWeightedPartialDerivSum_apply_baseField I.standing I.c1L10 hT' hc eE wE id hs,
      hV1def, derivationToFun_smul, castToFieldOrZero_val (hxLJ _ hγφg), hgE1v]
    have hV' : derivationToFun V s = F.valuePow (-γT) * U.denseData.sharpDerivationFn zd U.coeffValBound s := by
      rw [derivationToFun_apply_of_mem V hs, hV]
    rw [hV']
    have hθs := hθ1 s hs
    have hA : F.valuePow (γT - U.adaptedTower.φ) * F.valuePow (-γT) = F.valuePow (-U.adaptedTower.φ) := by
      rw [← xpow_add_of_mem_divisibleValueGroup hF hγφg (neg_mem hγTg)]; congr 1; ring
    have hB : F.valuePow (U.denseData.minDenseExponent zd - U.coeffValBound - U.denseData.thickExponentDefect c - U.adaptedTower.φ) =
        F.valuePow (-U.adaptedTower.φ) * F.valuePow (U.denseData.minDenseExponent zd - U.coeffValBound - U.denseData.thickExponentDefect c) := by
      rw [← xpow_add_of_mem_divisibleValueGroup hF (neg_mem hφg) (sub_mem (sub_mem hρg hCg) hσg)]; congr 1; ring
    linear_combination (U.denseData.sharpDerivationFn zd U.coeffValBound s) * hA + (derivationToFun θerr s) * hB + F.valuePow (-U.adaptedTower.φ) * hθs
  · simp only [derivationToFun_add, derivationToFun_smul]
    rw [derivationExtendKillingAdjoined_apply_adjoinedCoord I.standing I.c1L10 hT' hc V1 j, linearAdjoinedCoordDerivation_apply_adjoinedCoord I.standing I.c1L10 hT' hc H0 j, hθ2 j,
      monomialWeightedPartialDerivSum_apply_adjoinedCoord I.standing I.c1L10 hT' hc eG wG id (fun i => hRL' _ (hGe2 i).1) (fun i => hRL' _ (hGw i)) j,
      monomialWeightedPartialDerivSum_apply_adjoinedCoord I.standing I.c1L10 hT' hc eH wH Prod.fst (fun i => hRL' _ (hHe2 i).1)
        (fun i => hRL' _ (hHw i)) j,
      monomialWeightedPartialDerivSum_apply_adjoinedCoord I.standing I.c1L10 hT' hc eL wL id (fun i => hRL' _ (hLe2 i).1) (fun i => hRL' _ (hLw i)) j,
      monomialWeightedPartialDerivSum_apply_adjoinedCoord I.standing I.c1L10 hT' hc eE wE id (fun i => hRL' _ (hEe2 i).1) (fun i => hRL' _ (hEw i)) j]
    simp only [hH0v]
    have hs1 : ∀ (f : Fin U.denseCard → Ω), (∑ i, if id i = j then f i else 0) = f j := fun f => by
      rw [Finset.sum_eq_single j]
      · exact if_pos rfl
      · intro i _ hij; exact if_neg hij
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hs1 (fun i => F.valuePow (eG i) * wG i), hs1 (fun i => F.valuePow (eL i) * wL i),
      hs1 (fun i => F.valuePow (eE i) * wE i), hGv, hLv, hEv]
    have hsH : (∑ p : Fin U.denseCard × Fin U.denseCard, if p.1 = j then F.valuePow (eH p) * wH p else 0) =
        ∑ q, (U.scaledHCoeff zd j q - U.residueHMatrix zd j q) * c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock q) := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
      · exact Finset.sum_congr rfl fun q _ => by rw [if_pos rfl]; exact hHv (j, q)
      · intro i _ hij; exact Finset.sum_eq_zero fun q _ => if_neg hij
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hsH]
    have hsum : ∑ q, U.residueHMatrix zd j q * c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock q) +
        ∑ q, (U.scaledHCoeff zd j q - U.residueHMatrix zd j q) * c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock q) =
        ∑ q, U.scaledHCoeff zd j q * c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock q) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun q _ => by ring
    have hN : F.valuePow (U.denseData.thresholdExponent M U.patternStep U.coeffValBound (U.denseData.thickExponentDefect c) - U.adaptedTower.φ) *
        F.valuePow (-(U.denseData.thresholdExponent M U.patternStep U.coeffValBound (U.denseData.thickExponentDefect c))) = F.valuePow (-U.adaptedTower.φ) := by
      rw [← xpow_add_of_mem_divisibleValueGroup hF (sub_mem hNg hφg) (neg_mem hNg)]; congr 1; ring
    have hsx : F.valuePow (-U.adaptedTower.φ) * F.valuePow U.patternStep = 1 := by
      rw [hs0, ← xpow_add_of_mem_divisibleValueGroup hF (neg_mem hφg) hφg, neg_add_cancel, NormalModule.xpow_zero_eq_one hF]
    linear_combination hsum + (derivationToFun D (c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock j)) -
        (U.scaledGCoeff zd j + F.valuePow U.patternStep * ∑ q, U.scaledHCoeff zd j q * c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock q) -
          U.denseData.logDerivativeOfMonomial zd j * c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock j))) * hN -
      (∑ q, U.scaledHCoeff zd j q * c.normalizedCoord (U.adaptedTower.tower.lastIdx U.denseBlock q)) * hsx

theorem denseCase_sEqPhi (I : DenseCaseInputs K F) (U : BoundedCaseChoices K F D) (hU : U.IsGoodSetup)
    (hsφ : newtonSlopeOfCoeffs U.α = ((U.adaptedTower.φ : ℝ) : EReal)) (hφL0 : ((U.adaptedTower.φ : ℝ) : EReal) < phiBaseField F D)
    (hs0 : U.patternStep = U.adaptedTower.φ) :
    Nonempty (DenseCase K F D U.adaptedTower.tower U.denseBlock) := by
  have hφg : U.adaptedTower.φ ∈ divisibleValueGroup K := hs0 ▸ hU.patternStep_mem_divisibleValueGroup
  exact ⟨denseCaseOfParts I U hU .exponentEqPhi (fun _ => U.adaptedTower.φ) U.ThickConclusionSEqPhi (fun _ _ _ => U.adaptedTower.φ)
    (exists_thickConclusionSEqPhi I U hU) (fun _ _ _ _ _ => hφg)
    (fun M hMg hM zd hzd hpat c γT hc hcl hown hTC htop =>
      good_on_chart_sEqPhi I U hU hsφ hφL0 hs0 M hMg hM zd hzd hpat c γT hc hcl hown hTC htop)⟩

end BoundedCaseChoices

end Foliation.Curves.Local.BoundedCase
