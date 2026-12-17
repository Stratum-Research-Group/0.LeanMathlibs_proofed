import Foliation.Curves.Local.ThickTowers.AdaptedTowerStatements
import Foliation.Curves.Local.ThickTowers.SmallChartSplittingAdapted
import Foliation.Curves.Local.ThickTowers.AdmissibleChartExists
import Foliation.Curves.Local.ThickTowers.CorrectionTermOnData
import Foliation.Curves.Local.Derivations.ValueGroup
import Foliation.Curves.Local.ThickTowers.OneElementBlocks
import Foliation.Curves.Local.ThickTowers.GoodnessOfRescaledDerivation
import Foliation.Curves.Local.ThickTowers.LieDerivativeGain
import Foliation.Curves.Local.ThickTowers.AdaptedChartConclusion
import Foliation.Curves.Local.ThickTowers.LowPartCoefficients
import Foliation.Curves.Local.ThickTowers.GoodRescalingWithSplitting

open scoped NNReal
open Foliation.Curves.Local.Derivations Finset

universe u

namespace Foliation.Curves.Local.ThickTowers

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

section Maps
variable {F : MonomialFrame K} {T : BlockTower Ω}

theorem apply_mem_normLtOneInSubalgebra_of_forall_cf_mem_normLtOneInSubalgebra (hT : T.IsBlockTower F) {c : TowerChart F T} (hc : c.IsTowerChart) (hCF : ChartFacts K F)
    (hB : TowerFieldsBasicFacts K F) (hF : F.IsMonomialFrame) (θ : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks))
    (h : ∀ e, ((basisCoeff hT hc hCF hB θ e : T.stageField F T.numBlocks) : Ω) ∈ normLtOneInSubalgebra (c.stageRing T.numBlocks)) :
    ∀ s : T.stageField F T.numBlocks, (s : Ω) ∈ c.stageRing T.numBlocks → ((θ s : T.stageField F T.numBlocks) : Ω) ∈ normLtOneInSubalgebra (c.stageRing T.numBlocks) := by
  intro s hs
  rw [eq_sum_basisCoeff_smul_basisDerivation hT hc hCF hB hF hCF.logDerivations_free θ, derivation_finset_sum_smul_apply hT hc hCF hB hF]
  simp only [IntermediateField.coe_sum, IntermediateField.coe_mul]
  refine sum_mem_normLtOneInSubalgebra_R_top hT hc hCF _ _ fun e _ => ?_
  rw [mul_comm]
  exact mul_mem_normLtOneInSubalgebra_R_top_left hT hc hCF (((hCF.logDerivations_free T hT c hc).2.1 e).1 s hs) (h e)

end Maps

section Case1
variable {F : MonomialFrame K} {D : Derivation k Ω Ω}

set_option maxHeartbeats 1600000 in

theorem adaptedChartWithData_of_index_pos (hStd : IsStandardFramedSetup K F) (hC : ChartFacts K F) (hO : DifferentialFormFacts K F) (hCD : ChartDerivedFacts K F)
    (A : AdaptedTowerData F D) (hAd : IsAdaptedTower A) (hS : A.toCyclicBlockSetting.IsStandard F) (hi : 0 < A.tieLength)
    (Dsh : Derivation k A.topField A.topField)
    (hDsh : ((A.φ + A.τ + 1 : ℝ) : EReal) ≤ derivationOrderOn A.topField (fun h => D h - (Dsh h : Ω)))
    (e₀ : ℝ) (he₀ : 0 < e₀) (Q : ℝ → RequirementRules A.tower) (hQ : ∀ γ, (Q γ).IsAdmissible F)
    (hind : ∀ γ γ' j, 1 ≤ j → (Q γ).required j = (Q γ').required j ∧ (Q γ).latticeExponents j = (Q γ').latticeExponents j ∧
      (Q γ).maxIdealExponents j = (Q γ').maxIdealExponents j ∧ (Q γ).residueConstants j = (Q γ').residueConstants j) :
    ExistsGoodRescalingWithSplitting A Dsh e₀ Q := by
  classical
  have hF : F.IsMonomialFrame := hStd.2
  haveI := charZero_of_std hStd
  have hΓ : divisibleValueGroup K ≠ ⊥ := divisibleValueGroup_ne_bot_of_isStandardSetup hStd.1
  obtain ⟨hmu, heps, hmuτ, -, -⟩ := adaptedMinMu_adaptedMinEps_bounds A
  obtain ⟨R0, hR0, η₀, hη, hη0, hηlt, hητ, hgap, h2top, hgtop, h2kill, h2w, h2L, h2phi, hg0, hnug,
    h2DDL, h2stab, h2H, h3⟩ := exists_small_chart_splitting_of_pos hStd hC hO A hAd hS hi Dsh hDsh
  set E := extendTopDerivation A Dsh with hE
  set Dp := A.splitByChart R0 E with hDp
  set w := singletonBlockElem A.tower (A.tieLength - 1) with hw
  set g := splitFactorTie R0 A.tieLength w E with hg
  set Dlow := lowPartTie R0 A.tieLength E with hDlow

  have hDp1 : Dp = splitDerivationTie R0 A.tieLength w E := by
    simp only [hDp, AdaptedTowerData.splitByChart, if_neg (show A.tieLength ≠ 0 by omega)]
    rfl
  have hsplit : ∀ x, E x = Dlow x + g * Dp x := by
    intro x
    rw [hDp1]
    simp only [splitDerivationTie, Derivation.smul_apply, smul_eq_mul, Derivation.sub_apply]
    rw [← mul_assoc, mul_inv_cancel₀ hg0, one_mul]
    simp only [hDlow]
    ring

  set μ := adaptedMinMu A with hμ
  have hgapR : ∀ p : A.tower.Index, (A.tower.breadthAt F p).toReal - η₀ ≤ R0.radius p := fun p => by
    have h := (hgap p).1
    rw [adaptedTowerData_b_eq_coe_toReal A p, ← EReal.coe_sub, EReal.coe_le_coe_iff] at h
    exact h
  have hη0p : ∀ p : A.tower.Index, 0 < η₀ := fun p => by
    have := rho_lt_b_toReal_of_isChart hO.tower_basic_facts A R0 hR0 p
    linarith [hgapR p]
  have hNp : ∀ p : A.tower.Index, ∃ N : ℝ, N ∈ divisibleValueGroup K ∧
      (A.tower.breadthAt F p).toReal + A.φ' + μ - 2 * η₀ < N ∧ N ≤ (A.tower.breadthAt F p).toReal + A.φ' + μ - η₀ :=
    fun p => exists_mem_divisibleValueGroup_Ioc hΓ (by linarith [hη0p p])
  choose Np0 hNpΓ hNp1 hNp2 using hNp

  set Np : A.tower.Index → ℝ := fun p => if A.tieLength ≤ p.1.val then Np0 p else 0 with hNpdef
  obtain ⟨N, hNΓ, hN1, hN2⟩ := exists_mem_divisibleValueGroup_Ioc hΓ (show A.φ + 3 * A.τ / 4 < A.φ + A.τ by linarith [A.hτ])
  have hCx : ∀ h : Ω, ∃ C : ℝ, C ∈ divisibleValueGroup K ∧ Max.max 0 (-addValReal h) < C ∧ C ≤ Max.max 0 (-addValReal h) + 1 :=
    fun h => exists_mem_divisibleValueGroup_Ioc hΓ (by linarith)
  choose Cx hCxΓ hCx1 hCx2 using hCx
  obtain ⟨kapGen, hkapGen⟩ := hR0.isBaseChart.residueField_fg
  set bR : A.tower.Index → ℝ := fun p => (A.tower.breadthAt F p).toReal with hbRdef

  set Cr : A.tower.Index → ℝ := fun p => Cx (derivNextDefect A R0 Dp p) with hCrdef
  set G := correctionTermOnData A R0 Dp Cr with hGdef
  have hGdep : ∀ p, DependsOnlyAbove p.1.val (G p) := dependsOnlyAbove_correctionTermOnData A R0 Dp Cr
  let altB : Bool := decide (∀ p : A.tower.Index, A.tieLength ≤ p.1.val → A.blockConst p = 0)
  let I : RuleIngredients F A.tower :=
    { tieCount := A.tieLength, baseChart := R0, η0 := η₀, φ := A.φ, φ' := A.φ', τ := A.τ, μ := μ, exponentMargin := e₀, coeffsVanish := altB,
      breadth := bR, β := A.β, remainderExponent := Np,
      remainderDeriv := fun p p' => basisDerivationExtension R0 (.inr (.inr p')) (derivNextDefect A R0 Dp p),
      remainder := derivNextDefect A R0 Dp, coordDeriv := fun p => Dp (chartRemainder R0 p),
      remainderPoleBound := Cr, coordDerivPoleBound := fun p => Cx (Dp (chartRemainder R0 p)), centrePoleBound := fun p => Cx (R0.center p),
      splitFactor := g, lowPartExponent := N,
      lowPartCoeff := fun e => ((basisCoeff A.isMaxThick.1 hR0 hC hO.tower_basic_facts (restrictDerivation A.topField Dlow) e : A.topField) : Ω),
      constants := Finset.univ.image A.blockConst, residueGenerators := kapGen, constantPartFn := G }
  have hvg : addValReal g = A.φ - A.φ' := by
    have h := hnug
    rw [nu_eq_neg_log_norm hg0] at h
    exact EReal.coe_injective h
  have hφ'Γ : altB = false → A.φ' ∈ divisibleValueGroup K := by
    intro hB
    have hne : ¬ ∀ p : A.tower.Index, A.tieLength ≤ p.1.val → A.blockConst p = 0 := by
      intro h; simp only [altB, decide_eq_false_iff_not] at hB; exact hB h
    push_neg at hne
    obtain ⟨p, hp, hcp⟩ := hne
    have hm := (A.blockConst_spec p hp).2 hcp
    have hpos : (0 : ℝ) < (A.tower.blockLen p.1 : ℝ) - (p.2.val : ℝ) := by
      have := p.2.isLt
      have : ((p.2.val : ℕ) : ℝ) < (A.tower.blockLen p.1 : ℝ) := by exact_mod_cast this
      linarith
    have e : A.φ' = (((A.tower.blockLen p.1 : ℚ) - (p.2.val : ℚ))⁻¹ : ℚ) • (((A.tower.blockLen p.1 : ℝ) - (p.2.val : ℝ)) * A.φ') := by
      rw [Rat.smul_def]; push_cast; field_simp
    rw [e]; exact Submodule.smul_mem _ _ hm
  have htieq : ∀ (hw : A.tieLength - 1 < A.tower.numBlocks), A.tower.blockLen ⟨A.tieLength - 1, hw⟩ = 1 := fun hw =>
    A.tieBlock_card_eq_one ⟨A.tieLength - 1, hw⟩ (by show A.tieLength - 1 < A.tieLength; omega)
  have hPost : I.NumericFacts :=
    { baseChart_eta := hη
      eta_lt_mu_div_ten := lt_of_lt_of_le hηlt (min_le_right _ _)
      mu_pos := hmu
      mu_le_tau_div_four := hmuτ
      remainderExponent_mem := fun p hp => by simp only [I, hNpdef, if_pos hp]; exact hNpΓ p
      remainderExponent_gt := fun p hp => by simp only [I, hNpdef, if_pos hp]; exact hNp1 p
      lowPartExponent_mem := hNΓ
      lowPartExponent_gt := hN1
      splitFactor_val_add := by simp only [I]; rw [hvg]; ring
      splitFactor_val_mem := addValReal_mem_divisibleValueGroup_of_isCompletedAlgClosureSetup hStd.1.2.2 hg0
      tie_breadth_eq := fun p hp => by
        obtain ⟨⟨b, hb⟩, t⟩ := p
        simp only at hp
        have hb' : b = A.tieLength - 1 := by simp only [I] at hp; omega
        subst hb'
        have h1 : A.tower.breadthAt F ⟨⟨A.tieLength - 1, hb⟩, t⟩ = breadth (A.tower.stageField F (A.tieLength - 1)) (singletonBlockElem A.tower (A.tieLength - 1)) := by
          unfold BlockTower.breadthAt BlockTower.elemAt
          rw [y_eq_singletonBlockElem hb (htieq hb) t]
        simp only [I, hbRdef]
        rw [h1, (A.tie_spec hi).2]; rfl
      tie_block_singleton := fun _ => by
        have hw : A.tieLength - 1 < A.tower.numBlocks := by have := A.tieLength_le; omega
        refine ⟨⟨⟨A.tieLength - 1, hw⟩, ⟨0, by rw [htieq hw]; omega⟩⟩, ?_⟩
        ext ⟨⟨b, hb⟩, t⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, I]
        constructor
        · intro h
          have hb' : b = A.tieLength - 1 := by omega
          subst hb'
          have ht : t.val = 0 := by have := t.isLt; have h2 := htieq hb; omega
          exact Sigma.ext rfl (heq_of_eq (Fin.ext ht))
        · intro h
          have := congrArg (fun p : A.tower.Index => p.1.val) h
          simp at this; omega
      phi_mem_of_not_coeffsVanish := fun hB => by
        have : A.φ = addValReal g + A.φ' := by rw [hvg]; ring
        simp only [I]; rw [this]
        exact add_mem (addValReal_mem_divisibleValueGroup_of_isCompletedAlgClosureSetup hStd.1.2.2 hg0) (hφ'Γ hB)
      breadth_eq_add_mul := fun p hp => by
                        have h := A.breadth_eq p hp
                        simp only [I, hbRdef]; rw [h]; rfl
      breadth_eq := fun p => adaptedTowerData_b_eq_coe_toReal A p
      baseChart_gap_le := hgapR
      exponentMargin_pos := he₀
      tau_pos := A.hτ }
  have hQ3 : ∀ p : A.tower.Index, I.tieCount ≤ p.1.val → ChartRequirement.IsAllowed F (A.tower.stageField F A.tower.numBlocks) (ChartRequirement.boundedPole (I.remainderPoleBound p) (I.remainder p)) := by
    intro p hp
    obtain ⟨hr, -, -⟩ := h3 p hp
    have hCΓ := hCxΓ (derivNextDefect A R0 Dp p)
    refine ⟨hCΓ, (hCx1 _).le, mul_mem (A.tower.L_mono F (Nat.zero_le _) (xpow_mem_frameFieldAlgClosure hF hCΓ)) hr, ?_⟩
    show ‖F.valuePow (Cx (derivNextDefect A R0 Dp p)) * derivNextDefect A R0 Dp p‖ ≤ 1
    by_cases h0 : derivNextDefect A R0 Dp p = 0
    · rw [h0, mul_zero, norm_zero]; exact zero_le_one
    · rw [norm_mul, norm_xpow hF hCΓ]
      have h1 : -addValReal (derivNextDefect A R0 Dp p) ≤ Cx (derivNextDefect A R0 Dp p) := le_trans (le_max_right _ _) (hCx1 _).le
      have h2 : ‖derivNextDefect A R0 Dp p‖ = Real.exp (-addValReal (derivNextDefect A R0 Dp p)) := by
        simp only [addValReal, neg_neg]; rw [Real.exp_log (norm_pos_iff.mpr h0)]
      rw [h2, ← Real.exp_add]
      exact Real.exp_le_one_iff.mpr (by linarith)

  have hgap0 : ∀ p, I.breadth p - I.η0 ≤ I.baseChart.radius p := hgapR
  have hSH : ∀ c : TowerChart F A.tower, c.IsTowerChart → (∀ b, c.blockData b ∈ I.admissibleData b c.dataPairs) →
      (toPrimitiveRules F I.requirementRules).Meets c →
      (∀ p, Np p ∈ c.lattice) ∧ (∀ p, I.centreDivisibilityExponent c.dataPairs p ∈ c.lattice) ∧
      (∀ p : A.tower.Index, A.tieLength ≤ p.1.val → ∀ p' : A.tower.Index, p.1.val ≤ p'.1.val →
        F.valuePow (-Np p) * basisDerivationExtension R0 (.inr (.inr p')) (derivNextDefect A R0 Dp p) ∈ c.stageRing A.tower.numBlocks) ∧
      (∀ p : A.tower.Index, c.center p - R0.center p ∈ monomialMulSet F.valuePow (c.stageRing p.1.val).toSubring (I.centreDivisibilityExponent c.dataPairs p)) ∧
      (∀ p : A.tower.Index, F.valuePow (c.radius p - R0.radius p) ∈ c.stageRing 0) ∧
      (∀ p : A.tower.Index, F.valuePow (I.centreDivisibilityExponent c.dataPairs p - R0.radius p) ∈ c.stageRing 0) ∧
      (∀ p : A.tower.Index, A.tieLength ≤ p.1.val → A.tower.breadthAt F p - (η₀ : EReal) < ((I.centreDivisibilityExponent c.dataPairs p : ℝ) : EReal)) := by
    intro c hc hadm hm
    refine ⟨fun p => ?_, fun p => ?_, fun p hp p' hp' => ?_, fun p => ?_, fun p => ?_, fun p => ?_, fun p hp => ?_⟩
    · by_cases hp : A.tieLength ≤ p.1.val
      · have h := I.mem_chartLattice_of_exponentInLattice_mem_baseItems hF hm (I.mem_baseItems_of_mem_baseIndexItems p (I.mem_baseIndexItems_of_mem_baseCoordItems hp (by simp [RuleIngredients.baseCoordItems])))
          (hPost.remainderExponent_mem p hp)
        simpa [I] using h
      · simp only [hNpdef, if_neg hp]; exact zero_mem _
    · exact I.mem_chartLattice_of_exponentInLattice_mem_baseItems hF hm (I.mem_baseItems_of_mem_baseIndexItems p (by simp [RuleIngredients.baseIndexItems]))
        (I.centreDivisibilityExponent_spec hc hadm hΓ hR0 hgap0 p).1
    · have hit : ChartRequirement.memMonomialMul (I.remainderExponent p) (I.remainderDeriv p p') ∈ I.topLevelItems := by
        unfold RuleIngredients.topLevelItems
        refine List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, RuleIngredients.mem_indexList p, ?_⟩))
        rw [if_pos hp]
        refine List.mem_append_left _ (List.mem_flatMap.2 ⟨p', RuleIngredients.mem_indexList p', ?_⟩)
        rw [if_pos hp']; simp
      obtain ⟨hr, -, hcl⟩ := h3 p hp
      have hNpp : I.remainderExponent p = Np0 p := by simp only [I, hNpdef, if_pos hp]
      have hdr : I.remainderDeriv p p' = ((R0.basisDerivation (.inr (.inr p')) ⟨derivNextDefect A R0 Dp p, hr⟩ : A.topField) : Ω) :=
        (basisDerivationExtension_mem_boundedDerivations_and_extends hO.maxThickTower_facts A.isMaxThick R0 _).2 ⟨derivNextDefect A R0 Dp p, hr⟩
      have hν : ((Np0 p : ℝ) : EReal) ≤ addVal (I.remainderDeriv p p') := by
        rw [hdr]
        refine le_trans ?_ (hcl p' hp')
        rw [adaptedTowerData_b_eq_coe_toReal A p, ← EReal.coe_add, EReal.coe_le_coe_iff]
        linarith [hNp2 p]
      have hok : ChartRequirement.IsAllowed F (A.tower.stageField F A.tower.numBlocks) (ChartRequirement.memMonomialMul (I.remainderExponent p) (I.remainderDeriv p p')) := by
        rw [hNpp]
        refine ⟨hNpΓ p, ?_, ?_⟩
        · refine mul_mem (A.tower.L_mono F (Nat.zero_le _) (xpow_mem_frameFieldAlgClosure hF (neg_mem (hNpΓ p)))) ?_
          rw [hdr]; exact SetLike.coe_mem _
        · rw [norm_mul, norm_xpow hF (neg_mem (hNpΓ p)), neg_neg]
          have := (coe_le_nu_iff' _ _).1 hν
          calc Real.exp (Np0 p) * ‖I.remainderDeriv p p'‖ ≤ Real.exp (Np0 p) * Real.exp (-Np0 p) :=
                mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
            _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hs := RuleIngredients.holdsIn_top_of_mem_topLevelItems (I := I) hF hm _ hit hok
      have h2 := hs.2.1
      simpa [hNpp, hNpdef, if_pos hp, I] using h2
    ·
      obtain ⟨hN'Γ, hlo, hle⟩ := I.centreDivisibilityExponent_spec hc hadm hΓ hR0 hgap0 p
      have haL : I.centreOffset c.dataPairs p ∈ A.tower.stageField F p.1 := sub_mem (hc.isBlockData p.1 p.2).1 (hR0.isBlockData p.1 p.2).1
      have hxL : F.valuePow (-I.centreDivisibilityExponent c.dataPairs p) ∈ A.tower.stageField F p.1 :=
        A.tower.L_mono F (Nat.zero_le _) (xpow_mem_frameFieldAlgClosure hF ((divisibleValueGroup K).neg_mem hN'Γ))
      have hnorm : ‖F.valuePow (-I.centreDivisibilityExponent c.dataPairs p) * I.centreOffset c.dataPairs p‖ ≤ 1 := by
        rw [norm_mul, norm_xpow hF ((divisibleValueGroup K).neg_mem hN'Γ), neg_neg]
        have := (coe_le_nu_iff' _ _).1 hle
        calc Real.exp (I.centreDivisibilityExponent c.dataPairs p) * ‖I.centreOffset c.dataPairs p‖ ≤ Real.exp (I.centreDivisibilityExponent c.dataPairs p) * Real.exp (-I.centreDivisibilityExponent c.dataPairs p) :=
              mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hit9 : ChartRequirement.memMonomialMul (I.centreDivisibilityExponent c.dataPairs p) (I.centreOffset c.dataPairs p) ∈ I.requirementRules p.1.val c.dataPairs :=
        I.mem_chartRequirementRules_of_mem_indexItems p rfl (by simp [RuleIngredients.indexItems])
      have hs9 : c.MemMonomialMul p.1.val (I.centreDivisibilityExponent c.dataPairs p) (I.centreOffset c.dataPairs p) :=
        holdsIn_of_meets_toPrimitiveRules hF I.requirementRules c hm (le_of_lt p.1.2) hit9 ⟨hN'Γ, mul_mem hxL haL, hnorm⟩
      have hxm := frame_xpow_add_of_mem_Lat hF c hc
      rw [mem_monomialMulSet_iff c.lattice F.valuePow (xpow_zero hF) hxm _ hs9.1]
      exact hs9.2.1
    · by_cases he : c.radius p = R0.radius p
      · rw [he, sub_self, xpow_zero hF]; exact (c.stageRing 0).one_mem
      · have hρ0Γ : R0.radius p ∈ divisibleValueGroup K := (hR0.isBlockData p.1 p.2).2.1
        have hρΓ : c.radius p ∈ divisibleValueGroup K := (hc.isBlockData p.1 p.2).2.1
        have hρ0ρ : R0.radius p ≤ c.radius p := (hadm p.1).2.1 p.2
        refine (I.xpow_mem_normLtOneInSubalgebra_of_positiveExponent_mem_baseItems hF hm (I.mem_baseItems_of_mem_baseIndexItems p ?_) ((divisibleValueGroup K).sub_mem hρΓ hρ0Γ)
          (sub_pos.2 (lt_of_le_of_ne hρ0ρ (Ne.symm he)))).1
        simp [RuleIngredients.baseIndexItems, dataExponent, TowerChart.dataPairs, I]
    · obtain ⟨hN'Γ, hlo, hle⟩ := I.centreDivisibilityExponent_spec hc hadm hΓ hR0 hgap0 p
      have hρ0Γ : R0.radius p ∈ divisibleValueGroup K := (hR0.isBlockData p.1 p.2).2.1
      have hlo0 : R0.radius p ≤ I.centreDivisibilityExponentLowerBound p := le_max_right _ _
      refine (I.xpow_mem_normLtOneInSubalgebra_of_positiveExponent_mem_baseItems hF hm (I.mem_baseItems_of_mem_baseIndexItems p ?_) ((divisibleValueGroup K).sub_mem hN'Γ hρ0Γ) ?_).1
      · simp [RuleIngredients.baseIndexItems, I]
      · have : R0.radius p < I.centreDivisibilityExponent c.dataPairs p := lt_of_le_of_lt hlo0 hlo
        linarith
    · obtain ⟨-, hlo, -⟩ := I.centreDivisibilityExponent_spec hc hadm hΓ hR0 hgap0 p
      have h1 : I.breadth p - I.η0 ≤ I.centreDivisibilityExponentLowerBound p := le_max_left _ _
      rw [adaptedTowerData_b_eq_coe_toReal A p, ← EReal.coe_sub, EReal.coe_lt_coe_iff]
      exact lt_of_le_of_lt h1 hlo
  have hQ3Rx : ∀ c : TowerChart F A.tower, c.IsTowerChart → (toPrimitiveRules F I.requirementRules).Meets c →
      ∀ p : A.tower.Index, A.tieLength ≤ p.1.val → derivNextDefect A R0 Dp p ∈ c.ringLocalizedMonomial A.tower.numBlocks := by
    intro c hc hm p hp
    have hit : ChartRequirement.boundedPole (I.remainderPoleBound p) (I.remainder p) ∈ I.topLevelItems := by
      unfold RuleIngredients.topLevelItems
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, RuleIngredients.mem_indexList p, ?_⟩))
      rw [if_pos hp]; simp
    obtain ⟨-, hx, hCl⟩ := RuleIngredients.holdsIn_top_of_mem_topLevelItems (I := I) hF hm _ hit (hQ3 p hp)
    exact mem_Rx_of_xpow_mul_mem hF A.isMaxThick.1 hC hc hCl hx
  have hcLat : ∀ c : TowerChart F A.tower, c.IsTowerChart → (toPrimitiveRules F I.requirementRules).Meets c →
      ∀ p : A.tower.Index, A.tieLength ≤ p.1.val → A.blockConst p ≠ 0 →
        ((A.tower.blockLen p.1 : ℝ) - (p.2.val : ℝ)) * A.φ' ∈ c.lattice := by
    intro c hc hm p hp hcp
    have hB : altB = false := by
      simp only [altB, decide_eq_false_iff_not]; intro h; exact hcp (h p hp)
    have hφ'L : A.φ' ∈ c.lattice :=
      I.mem_chartLattice_of_exponentInLattice_mem_baseItems hF hm (I.mem_baseItems_of_mem_baseStaticItems (by simp [RuleIngredients.baseStaticItems, I, hB])) (hφ'Γ hB)
    have e : ((A.tower.blockLen p.1 : ℝ) - (p.2.val : ℝ)) * A.φ' = ((A.tower.blockLen p.1 : ℤ) - (p.2.val : ℤ)) • A.φ' := by
      rw [zsmul_eq_mul]; push_cast; ring
    rw [e]; exact zsmul_mem hφ'L _
  have hGmem : ∀ c : TowerChart F A.tower, c.IsTowerChart → (∀ b, c.blockData b ∈ I.admissibleData b c.dataPairs) →
      (toPrimitiveRules F I.requirementRules).Meets c → ∀ p : A.tower.Index, I.tieCount ≤ p.1.val → I.constantPartFn p c.dataPairs ∈ A.tower.stageField F p.1 := by
    intro c hc hadm hm p hp
    exact correctionTermOnData_mem_L hStd hC hO hCD A R0 c hR0 hc Dp h2L Cr
      (RuleIngredients.xpow_mul_evalAlong_remainder_mem_chart (I := I) hF A.isMaxThick.1 hc hm hC.eval_dynamic hQ3) p hp
  have hpat : ∀ c : TowerChart F A.tower, c.IsTowerChart → (∀ b, c.blockData b ∈ I.admissibleData b c.dataPairs) →
      ∀ (b : Fin A.tower.numBlocks), A.tieLength ≤ b.val →
      (∀ (t' : Fin (A.tower.blockLen b)) (h : t'.val + 1 < A.tower.blockLen b),
        A.φ' ≤ c.radius ⟨b, ⟨t'.val + 1, h⟩⟩ - c.radius ⟨b, t'⟩) ∧
      (∀ s t' : Fin (A.tower.blockLen b), ¬ t'.val + 1 < A.tower.blockLen b → A.blockConst ⟨b, s⟩ ≠ 0 →
        A.φ' ≤ ((A.tower.blockLen b : ℝ) - ((s : ℕ) : ℝ)) * A.φ' + c.radius ⟨b, s⟩ - c.radius ⟨b, t'⟩) := by
    intro c hc hadm b hib
    have hA := (hadm b).2.2.1 hib
    cases hB : altB
    · have hA' : ∀ t t' : Fin (A.tower.blockLen b), c.radius ⟨b, t'⟩ - (t'.val : ℝ) * A.φ' = c.radius ⟨b, t⟩ - (t.val : ℝ) * A.φ' := by
        have h := hA
        simp only [I, hB] at h
        exact h
      refine ⟨fun t' h => ?_, fun s t' ht' _ => ?_⟩
      · have e := hA' t' ⟨t'.val + 1, h⟩
        push_cast at e
        linarith
      · have e := hA' s t'
        have ht : (t'.val : ℝ) + 1 = (A.tower.blockLen b : ℝ) := by
          have := t'.isLt
          have h2 : t'.val + 1 = A.tower.blockLen b := by omega
          exact_mod_cast h2
        have : ((A.tower.blockLen b : ℝ) - ((s : ℕ) : ℝ)) * A.φ' + c.radius ⟨b, s⟩ - c.radius ⟨b, t'⟩ = A.φ' := by
          rw [← ht]; linear_combination -e
        linarith
    · have hA' : ∀ t t' : Fin (A.tower.blockLen b), t'.val = t.val + 1 →
          bR ⟨b, t'⟩ - c.radius ⟨b, t'⟩ < bR ⟨b, t⟩ - c.radius ⟨b, t⟩ := by
        have h := hA
        simp only [I, hB] at h
        exact h
      refine ⟨fun t' h => ?_, fun s t' _ hcs => ?_⟩
      · have e := hA' t' ⟨t'.val + 1, h⟩ rfl
        have h1 := hPost.breadth_eq_add_mul ⟨b, ⟨t'.val + 1, h⟩⟩ hib
        have h2 := hPost.breadth_eq_add_mul ⟨b, t'⟩ hib
        simp only [I] at h1 h2
        push_cast at h1
        linarith
      · exfalso
        have hall : ∀ p : A.tower.Index, A.tieLength ≤ p.1.val → A.blockConst p = 0 := by
          simpa [altB] using hB
        exact hcs (hall ⟨b, s⟩ hib)
  have hGval : ∀ c : TowerChart F A.tower, c.IsTowerChart → (∀ b, c.blockData b ∈ I.admissibleData b c.dataPairs) →
      (toPrimitiveRules F I.requirementRules).Meets c →
      ∀ p : A.tower.Index, I.tieCount ≤ p.1.val → I.constantPartFn p c.dataPairs ≠ 0 → I.φ' < addValReal (I.constantPartFn p c.dataPairs) := by
    intro c hc hadm hm p hp
    obtain ⟨⟨b, hb⟩, t⟩ := p
    have hib : A.tieLength ≤ b := hp
    have hQ10 := RuleIngredients.xpow_mul_evalAlong_remainder_mem_chart (I := I) hF A.isMaxThick.1 hc hm hC.eval_dynamic hQ3
    have hGe : I.constantPartFn ⟨⟨b, hb⟩, t⟩ c.dataPairs = (chartBlockData A R0 c Dp (fun _ => 0) ⟨b, hb⟩).constantPart F.valuePow t :=
      correctionTermOnData_eq_chartBlockData_G hStd hC A R0 c hc Dp (fun _ => 0) Cr hQ10 ⟨b, hb⟩ hib t
    obtain ⟨-, hlat', hkap'⟩ := I.baseChart_coord_mem_and_lattice_le hPost hF hΓ hR0 hc hadm hm hkapGen
    have hSc := hSH c hc hadm hm
    have hκc : ∀ p : A.tower.Index, A.tieLength ≤ p.1.val → Dp (F.valuePow (c.radius p)) = 0 * F.valuePow (c.radius p) := by
      intro p _
      rw [zero_mul]
      exact h2kill _ (A.tower.L_mono F (Nat.zero_le _) (xpow_mem_frameFieldAlgClosure hF (hc.isBlockData p.1 p.2).2.1))
    obtain ⟨hp1, hp2⟩ := hpat c hc hadm ⟨b, hb⟩ hib
    rw [hGe]
    exact lt_addValReal_chartBlockData_G hStd hC hO hCD A R0 c hR0 hc hη hmu (lt_of_lt_of_le hηlt (min_le_right _ _)) Dp h2top
      (le_of_eq h2phi.symm) (fun _ => 0) hκc hlat' hkap' Np (I.centreDivisibilityExponent c.dataPairs) hSc.1 hSc.2.1 hSc.2.2.1
      (fun p hp => (adaptedTowerData_b_eq_coe_toReal A p).symm ▸ (by
        rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; simp only [hNpdef, if_pos hp]; linarith [hNp1 p]))
      (hQ3Rx c hc hm) hSc.2.2.2.1 hSc.2.2.2.2.1 hSc.2.2.2.2.2.1 hSc.2.2.2.2.2.2 (hcLat c hc hm) ⟨b, hb⟩ hib t
      (lt_nu_chartBlockData_C hStd hO A R0 c hc Dp (fun _ => 0) ⟨b, hb⟩ hib hp1 hp2 t)
      (lt_nu_mul_chart_u hF c hc _ (Or.inl rfl))

  obtain ⟨c, hc, hadm, hmI, hmQ, ⟨hu0, hlat, hkap⟩, hu0', ⟨hγΓ, hγlat, hγ1, hγ2, hγτ, hγa, hγb⟩, hmu2,
      hN', hsig, hEp, hQ10, hQ11⟩ :=
    I.exists_admissible_chart_meets_rules hPost hF hΓ A.isMaxThick.1 hC.exists_chart_meeting_requirements hC.eval_dynamic hC.lattice_change_of_chart hO.valueGroup_facts hR0 hkapGen hGdep hQ3
      hGval hGmem Q hQ hind

  have hSc := hSH c hc hadm hmI
  have hκ : ∀ p : A.tower.Index, A.tieLength ≤ p.1.val → Dp (F.valuePow (c.radius p)) = 0 * F.valuePow (c.radius p) := by
    intro p _
    rw [zero_mul]
    exact h2kill _ (A.tower.L_mono F (Nat.zero_le _) (xpow_mem_frameFieldAlgClosure hF (hc.isBlockData p.1 p.2).2.1))
  have hstar := fun (b : Fin A.tower.numBlocks) (hib : A.tieLength ≤ b.val) (t : Fin (A.tower.blockLen b)) =>
    derivation_u_expansion_in_chart hStd hC hO hCD A R0 c hR0 hc hη hmu (lt_of_lt_of_le hηlt (min_le_right _ _)) Dp h2top
      (fun _ => 0) hκ hlat hkap Np (I.centreDivisibilityExponent c.dataPairs) hSc.1 hSc.2.1 hSc.2.2.1
      (fun p hp => (adaptedTowerData_b_eq_coe_toReal A p).symm ▸ (by
        rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; simp only [hNpdef, if_pos hp]; linarith [hNp1 p]))
      (hQ3Rx c hc hmI) hSc.2.2.2.1 hSc.2.2.2.2.1 hSc.2.2.2.2.2.1 hSc.2.2.2.2.2.2 (hcLat c hc hmI) b hib t

  have hEext := (extendTopDerivation_mem_and_phi_le hO.maxThickTower_facts A Dsh hDsh).2.1
  have hEtop := (extendTopDerivation_mem_and_phi_le hO.maxThickTower_facts A Dsh hDsh).2.2.1
  have hDlowTop : ∀ a ∈ A.topField, Dlow a ∈ A.topField := fun a ha => by
    have e : Dlow a = E a - g * Dp a := by rw [hsplit a]; ring
    rw [e]; exact sub_mem (hEtop a ha) (mul_mem hgtop (h2top a ha))
  set gL : A.topField := ⟨g, hgtop⟩ with hgL
  have hsplitL : ∀ h : A.topField, ((Dsh h : A.topField) : Ω) = (restrictDerivation A.topField Dlow h : A.topField) + (gL : Ω) * Dp h := by
    intro h
    rw [restrictDerivation_apply hDlowTop, ← hEext h]; exact hsplit h
  have hsplitL' : ∀ h : A.topField, Dsh h = restrictDerivation A.topField Dlow h + gL * restrictDerivation A.topField Dp h := by
    intro h; apply Subtype.ext
    rw [IntermediateField.coe_add, IntermediateField.coe_mul, restrictDerivation_apply h2top]; exact hsplitL h
  have hgMU : c.IsMonomialTimesUnit A.tower.numBlocks (addValReal (gL : Ω)) gL := by
    have hit : ChartRequirement.monomialUnit I.splitFactor ∈ I.topLevelItems := by
      unfold RuleIngredients.topLevelItems
      exact List.mem_append_left _ (List.mem_append_right _ (by simp))
    have hvgΓ := addValReal_mem_divisibleValueGroup_of_isCompletedAlgClosureSetup hStd.1.2.2 hg0
    have hok : ChartRequirement.IsAllowed F (A.tower.stageField F A.tower.numBlocks) (ChartRequirement.monomialUnit I.splitFactor) := by
      right
      refine ⟨hvgΓ, ⟨mul_mem (A.tower.L_mono F (Nat.zero_le _) (xpow_mem_frameFieldAlgClosure hF (neg_mem hvgΓ))) hgtop, ?_⟩,
        ⟨mul_mem (A.tower.L_mono F (Nat.zero_le _) (xpow_mem_frameFieldAlgClosure hF hvgΓ)) (inv_mem hgtop), ?_⟩⟩
      · show ‖F.valuePow (-addValReal g) * g‖ ≤ 1
        rw [norm_mul, norm_xpow hF (neg_mem hvgΓ), neg_neg]
        simp only [addValReal]
        rw [Real.exp_neg, Real.exp_log (norm_pos_iff.mpr hg0), inv_mul_cancel₀ (norm_pos_iff.mpr hg0).ne']
      · show ‖F.valuePow (addValReal g) * g⁻¹‖ ≤ 1
        rw [norm_mul, norm_xpow hF hvgΓ, norm_inv]
        simp only [addValReal, neg_neg]; rw [Real.exp_log (norm_pos_iff.mpr hg0)]
        rw [mul_inv_cancel₀ (norm_pos_iff.mpr hg0).ne']
    rcases RuleIngredients.holdsIn_top_of_mem_topLevelItems (I := I) hF hmI _ hit hok with h | h
    · exact absurd h hg0
    · exact h
  have hgLat : addValReal g ∈ c.lattice := hgMU.2.1
  have hQ5 : ∀ e, F.valuePow (-N) * ((basisCoeff A.isMaxThick.1 hR0 hC hO.tower_basic_facts (restrictDerivation A.topField Dlow) e : A.topField) : Ω)
      ∈ c.stageRing A.tower.numBlocks := by
    intro e
    have hit : ChartRequirement.memMonomialMul I.lowPartExponent (I.lowPartCoeff e) ∈ I.topLevelItems := by
      unfold RuleIngredients.topLevelItems
      exact List.mem_append_right _ (List.mem_map.2 ⟨e, Finset.mem_toList.2 (Finset.mem_univ e), rfl⟩)
    have hok : ChartRequirement.IsAllowed F (A.tower.stageField F A.tower.numBlocks) (ChartRequirement.memMonomialMul I.lowPartExponent (I.lowPartCoeff e)) := by
      have hb := le_nu_cf_frameCombination_of_index_pos hStd hC hO A hi Dsh hDsh R0 hR0 η₀ hη hητ e
      have hν : ((N : ℝ) : EReal) ≤ addVal (I.lowPartCoeff e) :=
        le_trans (EReal.coe_le_coe_iff.2 hN2) hb
      refine ⟨hNΓ, mul_mem (A.tower.L_mono F (Nat.zero_le _) (xpow_mem_frameFieldAlgClosure hF (neg_mem hNΓ))) (SetLike.coe_mem _), ?_⟩
      rw [norm_mul, norm_xpow hF (neg_mem hNΓ), neg_neg]
      have := (coe_le_nu_iff' _ _).1 hν
      calc Real.exp N * ‖I.lowPartCoeff e‖ ≤ Real.exp N * Real.exp (-N) :=
            mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    exact (RuleIngredients.holdsIn_top_of_mem_topLevelItems (I := I) hF hmI _ hit hok).2.1
  have hmN : F.valuePow (N - ∑ p, (c.radius p - R0.radius p) - I.rescalingExponent c.dataPairs) ∈ normLtOneInSubalgebra (c.stageRing 0) := by
    have h := (hEp.2.2.2.2.2.2.2 A.tower.numBlocks le_rfl).2
    have e : I.exponentShiftBelow c.dataPairs A.tower.numBlocks = ∑ p, (c.radius p - R0.radius p) := by
      simp only [RuleIngredients.exponentShiftBelow, dataExponent, TowerChart.dataPairs, I]
      congr 1
      ext p; simp [p.1.isLt]
    rwa [e] at h
  have hNL : N ∈ c.lattice := I.mem_chartLattice_of_exponentInLattice_mem_baseItems hF hmI (I.mem_baseItems_of_mem_baseStaticItems (by simp [RuleIngredients.baseStaticItems, I])) hNΓ
  have hw : A.tieLength - 1 < A.tower.numBlocks := by have := A.tieLength_le; omega
  set pw : A.tower.Index := ⟨⟨A.tieLength - 1, hw⟩, ⟨0, by rw [htieq hw]; omega⟩⟩ with hpwdef
  have hpw : pw.1.val + 1 = A.tieLength := by show A.tieLength - 1 + 1 = A.tieLength; omega
  have hpw1 : ∀ p : A.tower.Index, p.1.val + 1 = A.tieLength → p = pw := by
    rintro ⟨⟨b, hb⟩, t⟩ h
    simp only at h
    have hb' : b = A.tieLength - 1 := by omega
    subst hb'
    have ht : t.val = 0 := by have := t.isLt; have h2 := htieq hb; omega
    exact Sigma.ext rfl (heq_of_eq (Fin.ext ht))
  have hLi : ∀ a ∈ A.tower.stageField F 0, a ∈ A.tower.stageField F (A.tieLength - 1) := fun a ha => A.tower.L_mono F (Nat.zero_le _) ha
  have hx : ∀ l, Dp (c.monomial l) = 0 := fun l =>
    h2kill _ (hLi _ (xpow_mem_frameFieldAlgClosure hF (mem_divisibleValueGroup_of_mem_lat' c hc (AddSubgroup.subset_closure ⟨l, rfl⟩))))
  have ht : ∀ j, Dp (F.residueCoord j) = 0 := fun j =>
    h2kill _ (hLi _ (hO.tower_basic_facts.2.1 (le_relAlgClosure _ (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩))))
  have huL : ∀ p : A.tower.Index, c.normalizedCoord p ∈ A.tower.stageField F (p.1.val + 1) := fun p =>
    (mem_L_and_norm_le_one_of_mem_chart_R hC.truncations_regularLocal A.isMaxThick.1 c hc (Nat.succ_le_of_lt p.1.isLt) (chart_coord_mem_ring_succ c p)).1
  have htie : ∀ p : A.tower.Index, p.1.val + 1 < A.tieLength → Dp (c.normalizedCoord p) = 0 := fun p hp =>
    h2kill _ (A.tower.L_mono F (by omega) (huL p))
  have hwu : Dp (c.normalizedCoord pw) = F.valuePow (-c.radius pw) := by
    have hρΓ : c.radius pw ∈ divisibleValueGroup K := (hc.isBlockData pw.1 pw.2).2.1
    have hx0 : Dp (F.valuePow (-c.radius pw)) = 0 := h2kill _ (hLi _ (xpow_mem_frameFieldAlgClosure hF (neg_mem hρΓ)))
    have haL : c.center pw ∈ A.tower.stageField F (A.tieLength - 1) := (hO.tower_basic_facts.2.2.2.2 A.tower A.isMaxThick.1 c hc pw).1
    have hyw : A.tower.elemAt pw = w := y_eq_singletonBlockElem hw (htieq hw) _
    have hu : c.normalizedCoord pw = F.valuePow (-c.radius pw) * (A.tower.elemAt pw - c.center pw) := by
      simp only [TowerChart.normalizedCoord]; rw [xpow_neg hF hρΓ, div_eq_mul_inv, mul_comm]
    rw [hu, Derivation.leibniz, hx0, smul_zero, add_zero, smul_eq_mul, map_sub, hyw, h2w,
      h2kill _ haL, sub_zero, mul_one]
  have hLJ : ∀ a ∈ A.tower.stageField F A.tower.numBlocks, Dp a ∈ A.tower.stageField F A.tower.numBlocks := h2top
  have hsigJ : I.exponentShiftBelow c.dataPairs A.tower.numBlocks = rhoShiftSum R0 c := by
    simp only [RuleIngredients.exponentShiftBelow, dataExponent, TowerChart.dataPairs, I, rhoShiftSum]
    congr 1
    ext p; simp
  have hφ2L : I.rescaledSplitOrder c.dataPairs ∈ c.lattice := sub_mem hγlat hgLat

  have hE3 : ∀ (b : Fin A.tower.numBlocks) (hib : A.tieLength ≤ b.val) (t : Fin (A.tower.blockLen b)), ∃ E : Ω,
      Dp (c.normalizedCoord ⟨b, t⟩) = (chartBlockData A R0 c Dp (fun _ => 0) b).constantPart F.valuePow t +
        (chartBlockData A R0 c Dp (fun _ => 0) b).companionPart F.valuePow t + E ∧
      E ∈ AddSubmonoid.closure {z | ∃ N ∈ c.lattice, A.φ' + μ / 2 < N ∧
        F.valuePow (N - I.rescaledSplitOrder c.dataPairs) ∈ normLtOneInSubalgebra (c.stageRing 0) ∧ ∃ r ∈ c.stageRing A.tower.numBlocks, z = F.valuePow N * r} ∧
      ∃ m ∈ normLtOneInSubalgebra (c.stageRing A.tower.numBlocks), E = F.valuePow (I.rescaledSplitOrder c.dataPairs) * m := by
    intro b hib t
    obtain ⟨e0, es, hid, he0, hNlat, hNμ, hes⟩ := hstar b hib t
    have hEs : ∀ s ∈ yIndicesBelow A b, F.valuePow (-c.radius ⟨b, t⟩ + (I.centreDivisibilityExponent c.dataPairs ⟨b, t⟩ - R0.radius s - rhoShiftSum R0 c) + Np s
        - I.rescaledSplitOrder c.dataPairs) ∈ normLtOneInSubalgebra (c.stageRing 0) := by
      intro s hs
      have hsi : A.tieLength ≤ s.1.val := (Finset.mem_filter.mp (Finset.mem_filter.mp hs).1).2
      have hsb : s.1.val < b.val := (Finset.mem_filter.mp hs).2
      have h := (hEp.2.2.2.1 ⟨b, t⟩ s hsi hsb A.tower.numBlocks le_rfl).2
      rw [hsigJ] at h
      convert h using 2
      ring
    refine ⟨e0 + ∑ s ∈ yIndicesBelow A b, es s, by rw [hid]; ring, ?_, ?_⟩
    · refine AddSubmonoid.add_mem _ (AddSubmonoid.subset_closure ?_) (AddSubmonoid.sum_mem _ fun s hs => ?_)
      · obtain ⟨r, hr, rfl⟩ := he0
        exact ⟨_, hNlat, hNμ, (hEp.2.2.1 ⟨b, t⟩ hib).2, r, hr, rfl⟩
      · obtain ⟨hesm, hlat2, hμ2⟩ := hes s hs
        obtain ⟨r, hr, hr'⟩ := hesm
        exact AddSubmonoid.subset_closure ⟨_, hlat2, hμ2, hEs s hs, r, hr, hr'⟩
    · obtain ⟨m, hm1, hm2, hmeq⟩ := exists_xpow_mul_mem_maximalIdeal_of_sum_mem_monomialMulSet hStd hC A.isMaxThick.1 c hc (yIndicesBelow A b)
        (fun s => -c.radius ⟨b, t⟩ + (I.centreDivisibilityExponent c.dataPairs ⟨b, t⟩ - R0.radius s - rhoShiftSum R0 c) + Np s) hφ2L hNlat
        (fun s hs => (hes s hs).2.1) (hEp.2.2.1 ⟨b, t⟩ hib).2 hEs he0 (fun s hs => (hes s hs).1)
      exact ⟨m, ⟨hm1, hm2⟩, hmeq⟩
  obtain ⟨-, hlat', hkap'⟩ := I.baseChart_coord_mem_and_lattice_le hPost hF hΓ hR0 hc hadm hmI hkapGen

  have hpack : ∃ (θ V W : Derivation k A.topField A.topField),
      (∀ h : A.topField, (V h : Ω) = F.valuePow (-I.rescalingExponent c.dataPairs) * (Dsh h : Ω)) ∧ IsGoodLogDerivation c V ∧
      θ ∈ c.logDerivations ∧ (∀ h : A.topField, ((θ h : A.topField) : Ω) = F.valuePow (addValReal g - I.rescalingExponent c.dataPairs) * Dp h) ∧
      W ∈ c.logDerivations ∧ (∀ h : A.topField, (V h : Ω) = (F.valuePow (-addValReal g) * g) * ((θ h : A.topField) : Ω) +
        F.valuePow (N - ∑ p, (c.radius p - R0.radius p) - I.rescalingExponent c.dataPairs) * ((W h : A.topField) : Ω)) ∧
      (altB = false → (∀ s : A.topField, (s : Ω) ∈ c.stageRing A.tower.numBlocks → ((θ s : A.topField) : Ω) ∈ normLtOneInSubalgebra (c.stageRing A.tower.numBlocks)) ∧
        c.IsGoodDerivation θ) ∧
      (altB = true → ∃ s : A.topField, (s : Ω) = c.normalizedCoord pw ∧ ((θ s : A.topField) : Ω) = 1 ∧ (V s : Ω) ∈ c.stageRing A.tower.numBlocks ∧
        (V s : Ω)⁻¹ ∈ c.stageRing A.tower.numBlocks ∧ ‖(V s : Ω)‖ = 1) := by
    cases hB : altB
    ·
      have hγa' : I.rescalingExponent c.dataPairs = A.φ := hγa hB
      have hφ'L : A.φ' ∈ c.lattice :=
        I.mem_chartLattice_of_exponentInLattice_mem_baseItems hF hmI (I.mem_baseItems_of_mem_baseStaticItems (by simp [RuleIngredients.baseStaticItems, I, hB])) (hφ'Γ hB)
      have hφ'Γ' := hφ'Γ hB
      have hLJ' : ∀ a ∈ A.tower.stageField F A.tower.numBlocks, F.valuePow (-A.φ') * Dp a ∈ A.tower.stageField F A.tower.numBlocks := fun a ha =>
        mul_mem (A.tower.L_mono F (Nat.zero_le _) (xpow_mem_frameFieldAlgClosure hF (neg_mem hφ'Γ'))) (h2top a ha)
      have hgap' : ∀ p : A.tower.Index, p.1.val + 1 = A.tieLength →
          -A.φ' - c.radius p ∈ c.lattice ∧ F.valuePow (-A.φ' - c.radius p) ∈ normLtOneInSubalgebra (c.stageRing 0) := fun p hp =>
        ⟨sub_mem (neg_mem hφ'L) (hc.radius_mem_lattice p), (hEp.2.2.2.2.2.2.1 hB p hp).2⟩
      have hcc : ∀ p : A.tower.Index, A.tieLength ≤ p.1.val → A.blockConst p ∈ c.residueField := by
        intro p hp
        have hit : ChartRequirement.residueConstant (A.blockConst p) ∈ I.baseItems c.dataPairs :=
          I.mem_baseItems_of_mem_baseStaticItems (by simp [RuleIngredients.baseStaticItems, I]; exact Or.inr ⟨p.1, p.2, rfl⟩)
        exact holdsIn_of_meets_toPrimitiveRules hF I.requirementRules c hmI (Nat.zero_le _) (I.mem_chartRequirementRules_zero_of_mem_baseItems hit) (A.blockConst_spec p hp).1
      have halt : ∃ b : Fin A.tower.numBlocks, A.tieLength ≤ b.val ∧ ∃ s, A.blockConst ⟨b, s⟩ ≠ 0 := by
        have hne : ¬ ∀ p : A.tower.Index, A.tieLength ≤ p.1.val → A.blockConst p = 0 := by
          intro h; simp only [altB, decide_eq_false_iff_not] at hB; exact hB h
        push_neg at hne
        obtain ⟨⟨b, s⟩, hp, hcs⟩ := hne
        exact ⟨b, hp, s, hcs⟩
      have hy : ∀ p : A.tower.Index, A.tieLength ≤ p.1.val →
          F.valuePow (-A.φ') * Dp (c.normalizedCoord p) - ∑ s, companionMatrix (fun s => A.blockConst ⟨p.1, s⟩) p.2 s * c.normalizedCoord ⟨p.1, s⟩ ∈ smallMonomialSpan c := by
        intro p hp
        obtain ⟨⟨b, hb⟩, t⟩ := p
        have hib : A.tieLength ≤ b := hp
        obtain ⟨E0, hid, hE0, -⟩ := hE3 ⟨b, hb⟩ hib t
        have hphi2 : I.rescaledSplitOrder c.dataPairs = A.φ' := by
          show I.rescalingExponent c.dataPairs - addValReal g = A.φ'
          rw [hγa', hvg]; ring
        have hE0' : E0 ∈ AddSubmonoid.closure {z | ∃ N ∈ c.lattice, F.valuePow (N - A.φ') ∈ normLtOneInSubalgebra (c.stageRing 0) ∧
            ∃ r ∈ c.stageRing A.tower.numBlocks, z = F.valuePow N * r} := by
          refine AddSubmonoid.closure_mono ?_ hE0
          rintro z ⟨N, hN, -, hm, r, hr, rfl⟩
          exact ⟨N, hN, hphi2 ▸ hm, r, hr, rfl⟩
        have hQ10' := RuleIngredients.xpow_mul_evalAlong_remainder_mem_chart (I := I) hF A.isMaxThick.1 hc hmI hC.eval_dynamic hQ3
        have hGe : I.constantPartFn ⟨⟨b, hb⟩, t⟩ c.dataPairs = (chartBlockData A R0 c Dp (fun _ => 0) ⟨b, hb⟩).constantPart F.valuePow t :=
          correctionTermOnData_eq_chartBlockData_G hStd hC A R0 c hc Dp (fun _ => 0) Cr hQ10' ⟨b, hb⟩ hib t
        have hA := (hadm ⟨b, hb⟩).2.2.1 hib
        have hA' : ∀ t1 t2 : Fin (A.tower.blockLen ⟨b, hb⟩), c.radius ⟨⟨b, hb⟩, t2⟩ - (t2.val : ℝ) * A.φ' =
            c.radius ⟨⟨b, hb⟩, t1⟩ - (t1.val : ℝ) * A.φ' := by
          have h := hA
          simp only [I, hB] at h
          exact h
        have hpatt : ∀ t' : Fin (chartBlockData A R0 c Dp (fun _ => 0) ⟨b, hb⟩).length,
            (chartBlockData A R0 c Dp (fun _ => 0) ⟨b, hb⟩).ρ t' =
              (c.radius ⟨⟨b, hb⟩, t⟩ - (t.val : ℝ) * A.φ') + ((t' : ℕ) : ℝ) * A.φ' := fun t' => by
          have := hA' t t'
          show c.radius ⟨⟨b, hb⟩, t'⟩ = _
          linarith
        have hCe := monomial_neg_mul_companionPartOf c.lattice F.valuePow (xpow_zero hF) (frame_xpow_add_of_mem_Lat hF c hc) A.φ'
          (c.radius ⟨⟨b, hb⟩, t⟩ - (t.val : ℝ) * A.φ') hφ'L (chartBlockData A R0 c Dp (fun _ => 0) ⟨b, hb⟩).coeff
          (chartBlockData A R0 c Dp (fun _ => 0) ⟨b, hb⟩).ρ ((chartBlockData A R0 c Dp (fun _ => 0) ⟨b, hb⟩).rescaledCoord F.valuePow) hpatt t
        have hu' : (chartBlockData A R0 c Dp (fun _ => 0) ⟨b, hb⟩).rescaledCoord F.valuePow = fun s => c.normalizedCoord ⟨⟨b, hb⟩, s⟩ :=
          funext fun s => chartBlockData_u A R0 c Dp _ _ hF hc s
        have key := xpow_neg_mul_derivative_mem_normLtOneInSubalgebra_of_decomposition A.isMaxThick.1 hc hC hO.tower_basic_facts hF hφ'L (Dp (c.normalizedCoord ⟨⟨b, hb⟩, t⟩))
          ((chartBlockData A R0 c Dp (fun _ => 0) ⟨b, hb⟩).constantPart F.valuePow t) ((chartBlockData A R0 c Dp (fun _ => 0) ⟨b, hb⟩).companionPart F.valuePow t) 0 E0
          ⟨⟨b, hb⟩, t⟩ (fun s => companionMatrix (fun s => A.blockConst ⟨⟨b, hb⟩, s⟩) t s) (fun s => ⟨⟨b, hb⟩, s⟩)
          (le_of_lt hb) (by rw [hid]; ring) (add_nu_u_le_nu_derivation_u hStd A c hc Dp (le_of_eq h2phi.symm) _).2.2
          (by
              refine hCe.trans ?_
              simp only [Matrix.mulVec, dotProduct, hu']
              rfl)
          (fun s => companionMatrix_mem_of_forall_mem c.residueField _ (fun s => hcc ⟨⟨b, hb⟩, s⟩ hib) t s) (zero_mem _) (Or.inl rfl) hE0'
          ?_ ?_
        · obtain ⟨-, hM, heq, -⟩ := key
          have e : F.valuePow (-A.φ') * Dp (c.normalizedCoord ⟨⟨b, hb⟩, t⟩) -
              ∑ s, companionMatrix (fun s => A.blockConst ⟨⟨b, hb⟩, s⟩) t s * c.normalizedCoord ⟨⟨b, hb⟩, s⟩ =
              F.valuePow (-A.φ') * (chartBlockData A R0 c Dp (fun _ => 0) ⟨b, hb⟩).constantPart F.valuePow t + F.valuePow (-A.φ') * E0 := by
            rw [heq]; ring
          exact e ▸ hM
        · rw [← hGe]
          rcases hQ11 ⟨⟨b, hb⟩, t⟩ hib with h | h
          · exact Or.inl h
          · exact Or.inr ⟨_, h⟩
        · intro hG0 _
          rw [← hGe] at hG0 ⊢
          have h := (hEp.2.2.2.2.1 ⟨⟨b, hb⟩, t⟩ hib hG0).2
          rwa [hphi2] at h
      obtain ⟨hθL, hθG⟩ := restrictDerivation_xpow_smul_mem_lam_good_of_companion_block A.isMaxThick.1 hc hC hO.tower_basic_facts hF hCD hO.residueField_monomial_facts hφ'L Dp hLJ' hx ht htie
        (fun p hp => by rw [hpw1 p hp]; exact hwu) hgap' A.blockConst hcc hy halt
      have hinv : ∀ a ∈ A.topField, (F.valuePow (-A.φ') • Dp) a ∈ A.topField := fun a ha => by
        rw [Derivation.smul_apply, smul_eq_mul]; exact hLJ' a ha
      have hθ0 : ∀ h : A.topField, ((restrictDerivation A.topField (F.valuePow (-A.φ') • Dp) h : A.topField) : Ω) = F.valuePow (-A.φ') * Dp h := by
        intro h; rw [restrictDerivation_apply hinv, Derivation.smul_apply, smul_eq_mul]
      have hθ : ∀ h : A.topField, ((restrictDerivation A.topField (F.valuePow (-A.φ') • Dp) h : A.topField) : Ω) =
          F.valuePow (addValReal (gL : Ω) - I.rescalingExponent c.dataPairs) * (restrictDerivation A.topField Dp h : A.topField) := by
        intro h
        rw [hθ0, restrictDerivation_apply h2top, hγa']
        congr 2; show -A.φ' = addValReal g - A.φ; rw [hvg]; ring

      have hmaps := apply_mem_normLtOneInSubalgebra_of_forall_cf_mem_normLtOneInSubalgebra A.isMaxThick.1 hc hC hO.tower_basic_facts hF (restrictDerivation A.topField (F.valuePow (-A.φ') • Dp)) (by
        have h0 : (0 : Ω) ∈ normLtOneInSubalgebra (c.stageRing A.tower.numBlocks) := ⟨zero_mem _, by simp⟩
        intro e
        rcases e with l | j | p
        · rw [basisCoeff_inl, hθ0]
          simp [coordInLTop, TowerChart.coord, hx l, h0]
        · rw [basisCoeff_inr, hθ0]
          simp [coordInLTop, TowerChart.coord, ht j, h0]
        · rw [basisCoeff_inr, hθ0]
          simp only [coordInLTop, TowerChart.coord]
          rcases lt_trichotomy (p.1.val + 1) A.tieLength with hp | hp | hp
          · rw [htie p hp, mul_zero]; exact h0
          · rw [hpw1 p hp, hwu, ← xpow_add_of_mem_lat hc hF (neg_mem hφ'L) (neg_mem (hc.radius_mem_lattice pw))]
            have := (hgap' pw hpw).2
            rw [sub_eq_add_neg] at this
            exact mem_normLtOneInSubalgebra_R_top_of_mem_normLtOneInSubalgebra_R_zero A.isMaxThick.1 hc hC this
          · have hip : A.tieLength ≤ p.1.val := by omega
            have h1 := mem_normLtOneInSubalgebra_of_mem_smallMonomialSpan A.isMaxThick.1 hc hC hO.tower_basic_facts (hy p hip)
            have h2 : ∑ s, companionMatrix (fun s => A.blockConst ⟨p.1, s⟩) p.2 s * c.normalizedCoord ⟨p.1, s⟩ ∈ normLtOneInSubalgebra (c.stageRing A.tower.numBlocks) :=
              sum_mem_normLtOneInSubalgebra_R_top A.isMaxThick.1 hc hC _ _ fun s _ =>
                mul_mem_normLtOneInSubalgebra_R_top_left A.isMaxThick.1 hc hC
                  (mem_R_of_mem_kap A.isMaxThick.1 hc hC le_rfl
                    (companionMatrix_mem_of_forall_mem c.residueField _ (fun s => hcc ⟨p.1, s⟩ hip) p.2 s))
                  (u_mem_normLtOneInSubalgebra_R_top A.isMaxThick.1 hc hC hF _)
            have e : F.valuePow (-A.φ') * Dp (c.normalizedCoord p) = (F.valuePow (-A.φ') * Dp (c.normalizedCoord p) -
                ∑ s, companionMatrix (fun s => A.blockConst ⟨p.1, s⟩) p.2 s * c.normalizedCoord ⟨p.1, s⟩) +
                ∑ s, companionMatrix (fun s => A.blockConst ⟨p.1, s⟩) p.2 s * c.normalizedCoord ⟨p.1, s⟩ := by ring
            rw [e]; exact add_mem_normLtOneInSubalgebra_R_top A.isMaxThick.1 hc hC h1 h2)
      obtain ⟨V, hV1, hV2, W, hWL, hVW⟩ := exists_isGoodLogDerivation_rescaled_split_derivation A.isMaxThick.1 hc hC hO.tower_basic_facts hF R0 hR0 A.isMaxThick.2.1 hu0 hlat' hkap'
        Dsh (restrictDerivation A.topField Dlow) (restrictDerivation A.topField Dp) gL hsplitL' hgMU hγlat (restrictDerivation A.topField (F.valuePow (-A.φ') • Dp))
        hθ hθL hθG hNL hQ5 hmN
      refine ⟨restrictDerivation A.topField (F.valuePow (-A.φ') • Dp), V, W, hV1, hV2, hθL, fun h => ?_, hWL, hVW,
        fun _ => ⟨hmaps, hθG⟩, fun h => absurd h (by simp)⟩
      rw [hθ h, restrictDerivation_apply h2top]
    ·
      have hγ : I.rescalingExponent c.dataPairs = addValReal (gL : Ω) - c.radius pw := by
        have h1 := (hγb hB pw hpw).1
        have h2 := hPost.tie_breadth_eq pw hpw
        simp only [I] at h1 h2
        rw [h1, h2]; show A.φ + (-A.φ' - c.radius pw) = addValReal g - c.radius pw
        rw [hvg]; ring
      have hy : ∀ p : A.tower.Index, A.tieLength ≤ p.1.val → F.valuePow (c.radius pw) * Dp (c.normalizedCoord p) ∈ smallMonomialSpan c := by
        intro p hp
        obtain ⟨⟨b, hb⟩, t⟩ := p
        have hib : A.tieLength ≤ b := hp
        obtain ⟨E0, hid, hE0, -⟩ := hE3 ⟨b, hb⟩ hib t
        have hphi2 : I.rescaledSplitOrder c.dataPairs = -c.radius pw := by
          show I.rescalingExponent c.dataPairs - addValReal g = -c.radius pw
          rw [hγ]; ring
        have hE0' : E0 ∈ AddSubmonoid.closure {z | ∃ N ∈ c.lattice, F.valuePow (N - -c.radius pw) ∈ normLtOneInSubalgebra (c.stageRing 0) ∧
            ∃ r ∈ c.stageRing A.tower.numBlocks, z = F.valuePow N * r} := by
          refine AddSubmonoid.closure_mono ?_ hE0
          rintro z ⟨N, hN, -, hm, r, hr, rfl⟩
          exact ⟨N, hN, hphi2 ▸ hm, r, hr, rfl⟩
        have hQ10' := RuleIngredients.xpow_mul_evalAlong_remainder_mem_chart (I := I) hF A.isMaxThick.1 hc hmI hC.eval_dynamic hQ3
        have hGe : I.constantPartFn ⟨⟨b, hb⟩, t⟩ c.dataPairs = (chartBlockData A R0 c Dp (fun _ => 0) ⟨b, hb⟩).constantPart F.valuePow t :=
          correctionTermOnData_eq_chartBlockData_G hStd hC A R0 c hc Dp (fun _ => 0) Cr hQ10' ⟨b, hb⟩ hib t
        have hall : ∀ p : A.tower.Index, A.tieLength ≤ p.1.val → A.blockConst p = 0 := by simpa [altB] using hB
        have key := xpow_neg_mul_mem_smallMonomialSpan_of_decomposition A.isMaxThick.1 hc hC hO.tower_basic_facts hF (neg_mem (hc.radius_mem_lattice pw))
          (Dp (c.normalizedCoord ⟨⟨b, hb⟩, t⟩)) _ _ E0 (le_of_lt hb) hid ?_ ?_ ?_ hE0'
        · simpa using key
        · rw [← hGe]
          rcases hQ11 ⟨⟨b, hb⟩, t⟩ hib with h | h
          · exact Or.inl h
          · exact Or.inr ⟨_, h⟩
        · intro hG0
          rw [← hGe] at hG0 ⊢
          have h := (hEp.2.2.2.2.1 ⟨⟨b, hb⟩, t⟩ hib hG0).2
          rwa [hphi2] at h
        · simp only [TowerBlockData.companionPart]
          by_cases ht1 : t.val + 1 < A.tower.blockLen ⟨b, hb⟩
          · right
            refine ⟨c.radius ⟨⟨b, hb⟩, ⟨t.val + 1, ht1⟩⟩ - c.radius ⟨⟨b, hb⟩, t⟩,
              sub_mem (hc.radius_mem_lattice _) (hc.radius_mem_lattice _), ⟨⟨b, hb⟩, ⟨t.val + 1, ht1⟩⟩, ?_, ?_⟩
            · refine (companionPartOf_succ (q := (chartBlockData A R0 c Dp (fun _ => 0) ⟨b, hb⟩).length) F.valuePow _ _ _ _ t ht1).trans ?_
              congr 1
              exact chartBlockData_u A R0 c Dp _ _ hF hc ⟨t.val + 1, ht1⟩
            · have h := (hEp.2.2.2.2.2.1 hB ⟨⟨b, hb⟩, t⟩ ⟨⟨b, hb⟩, ⟨t.val + 1, ht1⟩⟩
                ⟨hib, rfl, rfl⟩).2
              rw [hphi2] at h
              convert h using 2
          · left
            exact companionPartOf_last_of_coeff_zero _ _ _ _ _ (fun s => hall ⟨⟨b, hb⟩, s⟩ hib) t ht1

      have hxρ : F.valuePow (c.radius pw) ∈ A.topField :=
        A.tower.L_mono F (Nat.zero_le _) (xpow_mem_frameFieldAlgClosure hF (hc.isBlockData pw.1 pw.2).2.1)
      have hLJ' : ∀ a ∈ A.topField, F.valuePow (c.radius pw) * Dp a ∈ A.topField := fun a ha => mul_mem hxρ (hLJ a ha)
      obtain ⟨hθL, h1, hθG⟩ := restrictDerivation_xpow_rho_smul_mem_lam_good A.isMaxThick.1 hc hC hO.tower_basic_facts hF pw hpw hpw1 Dp hLJ' hx ht htie hwu hy
      have hinv : ∀ a ∈ A.topField, (F.valuePow (c.radius pw) • Dp) a ∈ A.topField := fun a ha => by
        rw [Derivation.smul_apply, smul_eq_mul]; exact hLJ' a ha
      have hθ0 : ∀ h : A.topField, ((restrictDerivation A.topField (F.valuePow (c.radius pw) • Dp) h : A.topField) : Ω) =
          F.valuePow (c.radius pw) * Dp h := by
        intro h; rw [restrictDerivation_apply hinv, Derivation.smul_apply, smul_eq_mul]
      have hθ : ∀ h : A.topField, ((restrictDerivation A.topField (F.valuePow (c.radius pw) • Dp) h : A.topField) : Ω) =
          F.valuePow (addValReal (gL : Ω) - I.rescalingExponent c.dataPairs) * (restrictDerivation A.topField Dp h : A.topField) := by
        intro h
        rw [hθ0, restrictDerivation_apply h2top, hγ]
        congr 2; ring
      obtain ⟨V, hV1, hV2, W, hWL, hVW⟩ := exists_isGoodLogDerivation_rescaled_split_derivation A.isMaxThick.1 hc hC hO.tower_basic_facts hF R0 hR0 A.isMaxThick.2.1 hu0 hlat' hkap'
        Dsh (restrictDerivation A.topField Dlow) (restrictDerivation A.topField Dp) gL hsplitL' hgMU hγlat (restrictDerivation A.topField (F.valuePow (c.radius pw) • Dp))
        hθ hθL hθG hNL hQ5 hmN
      obtain ⟨heR, hen⟩ := xpow_neg_addValReal_mul_isUnit_of_monoUnit A.isMaxThick.1 hc hC hF hgMU
      have P := unit_coeff_of_eq_unit_smul_add_xpow_smul A.isMaxThick.1 hc hC hO.tower_basic_facts hF V _ W _ heR hen hWL
        (mem_normLtOneInSubalgebra_R_top_of_mem_normLtOneInSubalgebra_R_zero A.isMaxThick.1 hc hC hmN) hVW
      let s : A.topField := coordInLTop A.isMaxThick.1 hc hC hO.tower_basic_facts (.inr (.inr pw))
      have hs : (s : Ω) = c.normalizedCoord pw := rfl
      have hθs : ((restrictDerivation A.topField (F.valuePow (c.radius pw) • Dp) s : A.topField) : Ω) = 1 := by rw [hθ0, hs]; exact h1
      have hP := P.2 s (u_mem_R_top A.isMaxThick.1 hc hC pw) (by rw [hθs]; exact one_mem _) (by rw [hθs, norm_one])
      refine ⟨restrictDerivation A.topField (F.valuePow (c.radius pw) • Dp), V, W, hV1, hV2, hθL, fun h => ?_, hWL, hVW,
        fun h => absurd h (by simp), fun _ => ⟨s, hs, hθs, hP⟩⟩
      rw [hθ h, restrictDerivation_apply h2top]
  obtain ⟨θ, V, W, hV, hVG, hθL, hθ, hWL, hVW, hAx, hBx⟩ := hpack
  have hσL : ∑ p, (c.radius p - R0.radius p) ∈ c.lattice :=
    sum_mem fun p _ => sub_mem (hc.radius_mem_lattice p) (hlat' (hR0.radius_mem_lattice p))
  have hγ'L : N - ∑ p, (c.radius p - R0.radius p) - I.rescalingExponent c.dataPairs ∈ c.lattice := sub_mem (sub_mem hNL hσL) hγlat
  have hxg : ∀ z : Ω, (F.valuePow (-addValReal g) * g) * (F.valuePow (addValReal g - I.rescalingExponent c.dataPairs) * z) =
      F.valuePow (-I.rescalingExponent c.dataPairs) * (g * z) := by
    intro z
    have e : F.valuePow (-I.rescalingExponent c.dataPairs) = F.valuePow (-addValReal g) * F.valuePow (addValReal g - I.rescalingExponent c.dataPairs) := by
      rw [← xpow_add_of_mem_lat hc hF (neg_mem hgLat) (sub_mem hgLat hγlat)]; congr 1; ring
    rw [e]; ring
  have hlow : ∀ h : A.topField, F.valuePow (-I.rescalingExponent c.dataPairs) * Dlow h =
      F.valuePow (N - ∑ p, (c.radius p - R0.radius p) - I.rescalingExponent c.dataPairs) * ((W h : A.topField) : Ω) := by
    intro h
    have h1 : (Dsh h : Ω) = Dlow h + g * Dp h := by rw [← hEext h]; exact hsplit h
    linear_combination -(hV h) + hVW h - F.valuePow (-I.rescalingExponent c.dataPairs) * h1 + (F.valuePow (-addValReal g) * g) * hθ h + hxg (Dp h)
  have hBfalse : (∃ p : A.tower.Index, A.tieLength ≤ p.1.val ∧ A.blockConst p ≠ 0) → altB = false := by
    rintro ⟨p, hp, hcp⟩
    simp only [altB, decide_eq_false_iff_not]
    exact fun h => hcp (h p hp)
  have hBtrue : (∀ p : A.tower.Index, A.tieLength ≤ p.1.val → A.blockConst p = 0) → altB = true := by
    intro h; simp only [altB, decide_eq_true_eq]; exact h
  have hnotB : altB = true → ¬ ∃ p : A.tower.Index, A.tieLength ≤ p.1.val ∧ A.blockConst p ≠ 0 := by
    intro hB ⟨p, hp, hcp⟩
    have hall : ∀ p : A.tower.Index, A.tieLength ≤ p.1.val → A.blockConst p = 0 := by simpa [altB] using hB
    exact hcp (hall p hp)
  refine ⟨c, I.rescalingExponent c.dataPairs, ⟨hc, hγΓ, hγlat, hγ1, hγ2, hmQ, ⟨V, hV, hVG⟩, fun h => absurd h (by omega), fun _ => ?_⟩,
    R0, η₀, Dlow, Dp, g, hmu, heps, hmuτ, hR0, hη, hη0, hηlt, hητ, hlat', hkap', hu0,
    rfl, fun h => absurd h (by omega), fun _ => ⟨rfl, rfl⟩, hDlowTop, h2top, hgtop,
    fun h => by rw [← hEext h]; exact hsplit h, hg0, hgMU, hnug,
    ⟨_, hγ'L, hmN, W, hWL, hlow⟩,
    Submodule.subset_span (show IsBoundedDerivation Dp by unfold IsBoundedDerivation; rw [h2phi]; exact EReal.bot_lt_coe _),
    h2L, h2phi, h2DDL, h2stab, fun _ => ⟨h2kill, h2w⟩, fun h => absurd h (by omega), h2H, ?_, ?_, ?_, ?_, ?_⟩
  ·
    cases hB : altB
    · exact Or.inl (hγa hB)
    · obtain ⟨s, hs, -, hVs, hVi, hVn⟩ := hBx hB
      refine Or.inr ⟨(hγb hB pw hpw).2, ?_, ⟨s, by rw [hs]; exact u_mem_R_top A.isMaxThick.1 hc hC pw, ?_⟩⟩
      · intro hw' t
        have h := (hγb hB ⟨⟨A.tieLength - 1, hw'⟩, t⟩ (by show A.tieLength - 1 + 1 = A.tieLength; omega)).1
        rw [h, adaptedTowerData_b_eq_coe_toReal A ⟨⟨A.tieLength - 1, hw'⟩, t⟩]
        simp only [I, bR]
        rw [← EReal.coe_sub, ← EReal.coe_add]
      · rw [← hV s, hVn]; exact lt_irrefl 1
  ·
    choose! Er hEr using fun (p : A.tower.Index) (hp : A.tieLength ≤ p.1.val) => hE3 p.1 hp p.2
    refine ⟨fun _ => 0, fun p => (chartBlockData A R0 c Dp (fun _ => 0) p.1).constantPart F.valuePow p.2, Er, fun p hp => ?_⟩
    obtain ⟨hid, hcl, hm⟩ := hEr p hp
    have hQ10' := RuleIngredients.xpow_mul_evalAlong_remainder_mem_chart (I := I) hF A.isMaxThick.1 hc hmI hC.eval_dynamic hQ3
    have hGe : I.constantPartFn p c.dataPairs = (chartBlockData A R0 c Dp (fun _ => 0) p.1).constantPart F.valuePow p.2 :=
      correctionTermOnData_eq_chartBlockData_G hStd hC A R0 c hc Dp (fun _ => 0) Cr hQ10' p.1 hp p.2
    have hCe : (chartBlockData A R0 c Dp (fun _ => 0) p.1).companionPart F.valuePow p.2 = companionPartOf F.valuePow A.φ'
        (fun s => A.blockConst ⟨p.1, s⟩) (fun s => c.radius ⟨p.1, s⟩) (fun s => c.normalizedCoord ⟨p.1, s⟩) p.2 := by
      simp only [TowerBlockData.companionPart]
      congr 1; funext s; exact chartBlockData_u A R0 c Dp _ _ hF hc s
    refine ⟨⟨hκ p hp, fun _ => rfl, fun h => absurd h (by omega)⟩, ?_, rfl, ?_, ?_, hcl, hm⟩
    · rw [hid, hCe]; ring
    · beta_reduce; rw [← hGe]; exact hGmem c hc hadm hmI p hp
    · beta_reduce; rw [← hGe]
      rcases hQ11 p hp with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, hGval c hc hadm hmI p hp h.1, (hEp.2.2.2.2.1 p hp h.1).2⟩
  ·
    rintro (h0 | hex) b hib t t'
    · omega
    · have hB := hBfalse hex
      have hA := (hadm b).2.2.1 hib
      have h := hA
      simp only [I, hB] at h
      exact h t t'
  ·
    intro _
    constructor
    · intro hγφ
      by_contra hne
      have hB : altB = true := by
        cases hB' : altB
        · exfalso; apply hne
          have hne' : ¬ ∀ p : A.tower.Index, A.tieLength ≤ p.1.val → A.blockConst p = 0 := by
            intro h; simp only [altB, decide_eq_false_iff_not] at hB'; exact hB' h
          push_neg at hne'
          exact hne'
        · rfl
      have := (hγb hB pw hpw).2
      linarith
    · intro hex; exact hγa (hBfalse hex)
  ·
    intro _ hex
    have hB := hBfalse hex
    obtain ⟨hmaps, hθG⟩ := hAx hB
    have hφ'L : A.φ' ∈ c.lattice := I.mem_chartLattice_of_exponentInLattice_mem_baseItems hF hmI (I.mem_baseItems_of_mem_baseStaticItems (by simp [RuleIngredients.baseStaticItems, I, hB])) (hφ'Γ hB)
    obtain ⟨heR, hen⟩ := xpow_neg_addValReal_mul_isUnit_of_monoUnit A.isMaxThick.1 hc hC hF hgMU
    refine ⟨hφ'L, θ, fun h => ?_, hθL, hmaps, ?_, F.valuePow (-addValReal g) * g, rfl,
      fun h0 => by rw [h0, norm_zero] at hen; exact zero_ne_one hen, heR,
      inv_mem_R_top_of_norm_eq_one A.isMaxThick.1 hc hC heR hen, _, hγ'L, hmN, W, hWL, fun h => (hV h).symm.trans (hVW h)⟩
    · rw [hθ h, hγa hB]; congr 2; rw [hvg]; ring
    · rcases hθG with ⟨s, hs, hn⟩ | hlin
      · exact absurd (hmaps s hs).2 hn
      · exact hlin
  ·
    intro _ hall
    have hB := hBtrue hall
    obtain ⟨s, hs, hθs, hVs, hVi, hVn⟩ := hBx hB
    have hγ : I.rescalingExponent c.dataPairs = addValReal g - c.radius pw := by
      have h1 := (hγb hB pw hpw).1
      have h2 := hPost.tie_breadth_eq pw hpw
      simp only [I] at h1 h2
      rw [h1, h2]; show A.φ + (-A.φ' - c.radius pw) = addValReal g - c.radius pw
      rw [hvg]; ring
    refine ⟨fun b hib t t' htt => ?_, pw, hpw, θ, fun h => ?_, hθL, s, hs, hθs, ?_, ?_, ?_⟩
    · have hA := (hadm b).2.2.1 hib
      have hA' : ∀ t t' : Fin (A.tower.blockLen b), t'.val = t.val + 1 →
          bR ⟨b, t'⟩ - c.radius ⟨b, t'⟩ < bR ⟨b, t⟩ - c.radius ⟨b, t⟩ := by
        have h := hA
        simp only [I, hB] at h
        exact h
      have ht1 : t.val + 1 < A.tower.blockLen b := htt ▸ t'.isLt
      have ht' : t' = ⟨t.val + 1, ht1⟩ := Fin.ext htt
      refine ⟨hA' t t' htt, ?_⟩
      have h := (hEp.2.2.2.2.2.1 hB ⟨b, t⟩ ⟨b, t'⟩ (by subst ht'; exact ⟨hib, rfl, rfl⟩)).2
      exact h
    · rw [hθ h, hγ]; congr 2; ring
    · rw [← hV s]; intro h0; rw [h0, norm_zero] at hVn; exact zero_ne_one hVn
    · rw [← hV s]; exact hVs
    · rw [← hV s]; exact hVi

end Case1
end Foliation.Curves.Local.ThickTowers
