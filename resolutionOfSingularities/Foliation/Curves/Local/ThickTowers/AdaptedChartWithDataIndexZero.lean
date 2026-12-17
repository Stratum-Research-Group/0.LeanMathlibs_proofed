import Foliation.Curves.Local.ThickTowers.AdaptedTowerStatements
import Foliation.Curves.Local.ThickTowers.GoodRescalingWithSplitting
import Foliation.Curves.Local.ThickTowers.SmallChartSplittingAdapted
import Foliation.Curves.Local.ThickTowers.AdmissibleChartExists
import Foliation.Curves.Local.ThickTowers.CorrectionTermOnData
import Foliation.Curves.Local.Derivations.ValueGroup
import Foliation.Curves.Local.ThickTowers.OneElementBlocks
import Foliation.Curves.Local.ThickTowers.GoodnessOfRescaledDerivation
import Foliation.Curves.Local.ThickTowers.LieDerivativeGain
import Foliation.Curves.Local.ThickTowers.AdaptedChartConclusion
import Foliation.Curves.Local.ThickTowers.LowPartCoefficients
import Foliation.Curves.Local.ThickTowers.DerivationOrderOnFrameField

open scoped NNReal
open Foliation.Curves.Local.Derivations Finset

universe u

namespace Foliation.Curves.Local.ThickTowers

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

section Case0
variable {F : MonomialFrame K} {D : Derivation k Ω Ω}

theorem adaptedChartWithData_of_index_eq_zero (hStd : IsStandardFramedSetup K F) (hC : ChartFacts K F) (hO : DifferentialFormFacts K F) (hCD : ChartDerivedFacts K F)
    (A : AdaptedTowerData F D) (hAd : IsAdaptedTower A) (hS : A.toCyclicBlockSetting.IsStandard F) (hi : A.tieLength = 0)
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
  obtain ⟨hφ0, hφ'0, hab, hbb⟩ := A.noTie_spec hi
  obtain ⟨hmu, heps, hmuτ, -, -⟩ := adaptedMinMu_adaptedMinEps_bounds A
  obtain ⟨R0, hR0, η₀, hη, hη0, hηlt, hητ, hgap, h2top, h2x, h2t, h2L, h2phi, h2DDL, h2stab, h2H, h3⟩ :=
    exists_small_chart_splitting_of_eq_zero hStd hC hO A hAd hS hi Dsh hDsh
  set E := extendTopDerivation A Dsh with hE
  set Dp := A.splitByChart R0 E with hDp
  obtain ⟨-, hEeq, hEtop, -, -⟩ := extendTopDerivation_mem_and_phi_le hO.maxThickTower_facts A Dsh hDsh

  set Dlow : Derivation k Ω Ω := lowPartNoTie R0 A.residueX A.residueT E with hDlow
  have hDlowE : Dlow = E - Dp := by
    simp only [hDlow, hDp, AdaptedTowerData.splitByChart, if_pos hi, splitDerivationNoTie, sub_sub_cancel]
  have hDlowtop : ∀ a ∈ A.topField, Dlow a ∈ A.topField := fun a ha => by
    rw [hDlowE, Derivation.sub_apply]; exact sub_mem (hEtop a ha) (h2top a ha)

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
  let I : RuleIngredients F A.tower :=
    { tieCount := A.tieLength, baseChart := R0, η0 := η₀, φ := A.φ, φ' := A.φ', τ := A.τ, μ := μ, exponentMargin := e₀, coeffsVanish := false,
      breadth := bR, β := A.β, remainderExponent := Np,
      remainderDeriv := fun p p' => basisDerivationExtension R0 (.inr (.inr p')) (derivNextDefect A R0 Dp p),
      remainder := derivNextDefect A R0 Dp, coordDeriv := fun p => Dp (chartRemainder R0 p),
      remainderPoleBound := Cr, coordDerivPoleBound := fun p => Cx (Dp (chartRemainder R0 p)), centrePoleBound := fun p => Cx (R0.center p),
      splitFactor := 1, lowPartExponent := N,
      lowPartCoeff := fun e => ((basisCoeff A.isMaxThick.1 hR0 hC hO.tower_basic_facts (restrictDerivation A.topField Dlow) e : A.topField) : Ω),
      constants := Finset.univ.image A.blockConst ∪ Finset.univ.image A.residueX ∪ Finset.univ.image A.residueT,
      residueGenerators := kapGen, constantPartFn := G }
  have hv1 : addValReal (1 : Ω) = 0 := by simp [addValReal]
  have hPost : I.NumericFacts :=
    { baseChart_eta := hη
      eta_lt_mu_div_ten := lt_of_lt_of_le hηlt (min_le_right _ _)
      mu_pos := hmu
      mu_le_tau_div_four := hmuτ
      remainderExponent_mem := fun p hp => by simp only [I, hNpdef, if_pos hp]; exact hNpΓ p
      remainderExponent_gt := fun p hp => by simp only [I, hNpdef, if_pos hp]; exact hNp1 p
      lowPartExponent_mem := hNΓ
      lowPartExponent_gt := hN1
      splitFactor_val_add := by simp only [I]; rw [hv1, hφ0, hφ'0]; ring
      splitFactor_val_mem := by simp only [I]; rw [hv1]; exact zero_mem _
      tie_breadth_eq := fun p hp => by simp only [I] at hp; omega
      tie_block_singleton := fun h => by simp [I] at h
      phi_mem_of_not_coeffsVanish := fun _ => by simp only [I]; rw [hφ0]; exact zero_mem _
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
    intro c _ _ p _ _
    rw [hφ'0, mul_zero]; exact zero_mem _
  have hGmem : ∀ c : TowerChart F A.tower, c.IsTowerChart → (∀ b, c.blockData b ∈ I.admissibleData b c.dataPairs) →
      (toPrimitiveRules F I.requirementRules).Meets c → ∀ p : A.tower.Index, I.tieCount ≤ p.1.val → I.constantPartFn p c.dataPairs ∈ A.tower.stageField F p.1 := by
    intro c hc hadm hm p hp
    exact correctionTermOnData_mem_L hStd hC hO hCD A R0 c hR0 hc Dp h2L Cr
      (RuleIngredients.xpow_mul_evalAlong_remainder_mem_chart (I := I) hF A.isMaxThick.1 hc hm hC.eval_dynamic hQ3) p hp

  have hpat0 : ∀ c : TowerChart F A.tower, (∀ b, c.blockData b ∈ I.admissibleData b c.dataPairs) →
      ∀ (b : Fin A.tower.numBlocks) (t t' : Fin (A.tower.blockLen b)), c.radius ⟨b, t'⟩ = c.radius ⟨b, t⟩ := by
    intro c hadm b t t'
    have hA := (hadm b).2.2.1 (by simp only [I]; omega)
    simp only [I, Bool.false_eq_true, if_false, hφ'0, mul_zero, sub_zero] at hA
    exact hA t t'
  have hpat : ∀ c : TowerChart F A.tower, (∀ b, c.blockData b ∈ I.admissibleData b c.dataPairs) →
      ∀ (b : Fin A.tower.numBlocks), A.tieLength ≤ b.val →
      (∀ (t' : Fin (A.tower.blockLen b)) (h : t'.val + 1 < A.tower.blockLen b),
        A.φ' ≤ c.radius ⟨b, ⟨t'.val + 1, h⟩⟩ - c.radius ⟨b, t'⟩) ∧
      (∀ s t' : Fin (A.tower.blockLen b), ¬ t'.val + 1 < A.tower.blockLen b → A.blockConst ⟨b, s⟩ ≠ 0 →
        A.φ' ≤ ((A.tower.blockLen b : ℝ) - ((s : ℕ) : ℝ)) * A.φ' + c.radius ⟨b, s⟩ - c.radius ⟨b, t'⟩) := by
    intro c hadm b _
    refine ⟨fun t' h => ?_, fun s t' _ _ => ?_⟩
    · rw [hpat0 c hadm b t' ⟨t'.val + 1, h⟩, hφ'0, sub_self]
    · rw [hpat0 c hadm b t' s, hφ'0, mul_zero, zero_add, sub_self]

  set κc : TowerChart F A.tower → A.tower.Index → Ω := fun c p => Dp (F.valuePow (c.radius p)) / F.valuePow (c.radius p) with hκcdef
  have hκc : ∀ c : TowerChart F A.tower, c.IsTowerChart → ∀ p : A.tower.Index,
      Dp (F.valuePow (c.radius p)) = κc c p * F.valuePow (c.radius p) := by
    intro c hc p
    have hne : F.valuePow (c.radius p) ≠ 0 := hF.valuePow_ne_zero _ (hc.isBlockData p.1 p.2).2.1
    show Dp (F.valuePow (c.radius p)) = Dp (F.valuePow (c.radius p)) / F.valuePow (c.radius p) * F.valuePow (c.radius p)
    rw [div_mul_cancel₀ _ hne]
  have hκmem : ∀ c : TowerChart F A.tower, c.IsTowerChart → ∀ (L : IntermediateField k Ω), (∀ i, A.residueX i ∈ L) →
      ∀ p : A.tower.Index, κc c p ∈ L := by
    intro c hc L hL p
    obtain ⟨β, hβ, hβe⟩ := exists_logDeriv_mem_of_derivation_xpow hF Dp L A.residueX hL h2x (c.radius p) (hc.isBlockData p.1 p.2).2.1
    have hne : F.valuePow (c.radius p) ≠ 0 := hF.valuePow_ne_zero _ (hc.isBlockData p.1 p.2).2.1
    have : κc c p = β := by
      show Dp (F.valuePow (c.radius p)) / F.valuePow (c.radius p) = β
      rw [hβe]; field_simp
    rw [this]; exact hβ
  have hκnorm : ∀ c : TowerChart F A.tower, c.IsTowerChart → ∀ p : A.tower.Index, ‖κc c p‖ ≤ 1 := by
    intro c hc p
    have hk := hκmem c hc (residueCoordAlgClosure F) (fun i => (hab i).1) p
    by_cases h0 : κc c p = 0
    · rw [h0, norm_zero]; exact zero_le_one
    · exact le_of_eq (hO.residueField_monomial_facts.1 _ hk h0)
  have hGval : ∀ c : TowerChart F A.tower, c.IsTowerChart → (∀ b, c.blockData b ∈ I.admissibleData b c.dataPairs) →
      (toPrimitiveRules F I.requirementRules).Meets c →
      ∀ p : A.tower.Index, I.tieCount ≤ p.1.val → I.constantPartFn p c.dataPairs ≠ 0 → I.φ' < addValReal (I.constantPartFn p c.dataPairs) := by
    intro c hc hadm hm p hp
    obtain ⟨⟨b, hb⟩, t⟩ := p
    have hib : A.tieLength ≤ b := hp
    have hQ10 := RuleIngredients.xpow_mul_evalAlong_remainder_mem_chart (I := I) hF A.isMaxThick.1 hc hm hC.eval_dynamic hQ3
    have hGe : I.constantPartFn ⟨⟨b, hb⟩, t⟩ c.dataPairs = (chartBlockData A R0 c Dp (κc c) ⟨b, hb⟩).constantPart F.valuePow t :=
      correctionTermOnData_eq_chartBlockData_G hStd hC A R0 c hc Dp (κc c) Cr hQ10 ⟨b, hb⟩ hib t
    obtain ⟨-, hlat', hkap'⟩ := I.baseChart_coord_mem_and_lattice_le hPost hF hΓ hR0 hc hadm hm hkapGen
    have hSc := hSH c hc hadm hm
    obtain ⟨hp1, hp2⟩ := hpat c hadm ⟨b, hb⟩ hib
    rw [hGe]
    exact lt_addValReal_chartBlockData_G hStd hC hO hCD A R0 c hR0 hc hη hmu (lt_of_lt_of_le hηlt (min_le_right _ _)) Dp h2top
      (le_of_eq h2phi.symm) (κc c) (fun p _ => hκc c hc p) hlat' hkap' Np (I.centreDivisibilityExponent c.dataPairs) hSc.1 hSc.2.1 hSc.2.2.1
      (fun p hp => (adaptedTowerData_b_eq_coe_toReal A p).symm ▸ (by
        rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; simp only [hNpdef, if_pos hp]; linarith [hNp1 p]))
      (hQ3Rx c hc hm) hSc.2.2.2.1 hSc.2.2.2.2.1 hSc.2.2.2.2.2.1 hSc.2.2.2.2.2.2 (hcLat c hc hm) ⟨b, hb⟩ hib t
      (lt_nu_chartBlockData_C hStd hO A R0 c hc Dp (κc c) ⟨b, hb⟩ hib hp1 hp2 t)
      (lt_nu_mul_chart_u hF c hc _ (Or.inr ⟨hφ'0, hκnorm c hc _⟩))

  obtain ⟨c, hc, hadm, hmI, hmQ, ⟨hu0, hlat, hkap⟩, hu0', ⟨hγΓ, hγlat, hγ1, hγ2, hγτ, hγa, hγb⟩, hmu2,
      hN', hsig, hEp, hQ10, hQ11⟩ :=
    I.exists_admissible_chart_meets_rules hPost hF hΓ A.isMaxThick.1 hC.exists_chart_meeting_requirements hC.eval_dynamic hC.lattice_change_of_chart hO.valueGroup_facts hR0 hkapGen hGdep hQ3
      hGval hGmem Q hQ hind
  have hγ0 : I.rescalingExponent c.dataPairs = 0 := by rw [hγa rfl]; exact hφ0

  have hSc := hSH c hc hadm hmI
  have hstar := fun (b : Fin A.tower.numBlocks) (hib : A.tieLength ≤ b.val) (t : Fin (A.tower.blockLen b)) =>
    derivation_u_expansion_in_chart hStd hC hO hCD A R0 c hR0 hc hη hmu (lt_of_lt_of_le hηlt (min_le_right _ _)) Dp h2top
      (κc c) (fun p _ => hκc c hc p) hlat hkap Np (I.centreDivisibilityExponent c.dataPairs) hSc.1 hSc.2.1 hSc.2.2.1
      (fun p hp => (adaptedTowerData_b_eq_coe_toReal A p).symm ▸ (by
        rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; simp only [hNpdef, if_pos hp]; linarith [hNp1 p]))
      (hQ3Rx c hc hmI) hSc.2.2.2.1 hSc.2.2.2.2.1 hSc.2.2.2.2.2.1 hSc.2.2.2.2.2.2 (hcLat c hc hmI) b hib t

  have hφ'L : A.φ' ∈ c.lattice := by rw [hφ'0]; exact zero_mem _
  have hphi2 : I.rescaledSplitOrder c.dataPairs = A.φ' := by
    show I.rescalingExponent c.dataPairs - addValReal (1 : Ω) = A.φ'
    rw [hγ0, hv1, hφ'0]; ring
  have hsigJ : rhoShiftSum R0 c = I.exponentShiftBelow c.dataPairs A.tower.numBlocks := by
    unfold rhoShiftSum RuleIngredients.exponentShiftBelow
    rw [Finset.filter_true_of_mem (fun p _ => p.1.isLt)]
    rfl

  have hkapc : ∀ z, z ∈ I.constants → z ∈ residueCoordAlgClosure F → z ∈ c.residueField := by
    intro z hz hk
    have hit : ChartRequirement.residueConstant z ∈ I.baseItems c.dataPairs := by
      refine I.mem_baseItems_of_mem_baseStaticItems ?_
      unfold RuleIngredients.baseStaticItems
      exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_map.2 ⟨z, Finset.mem_toList.2 hz, rfl⟩)))
    exact holdsIn_of_meets_toPrimitiveRules hF I.requirementRules c hmI (Nat.zero_le _) (I.mem_chartRequirementRules_zero_of_mem_baseItems hit) hk
  have hQ6a : ∀ l, A.residueX l ∈ c.residueField := fun l => hkapc _ (by simp [I]) (hab l).1
  have hQ6b : ∀ j, A.residueT j ∈ c.residueField := fun j => hkapc _ (by simp [I]) (hbb j).1
  have hcK : ∀ p : A.tower.Index, A.blockConst p ∈ c.residueField := fun p => hkapc _ (by simp [I]) (A.blockConst_spec p (by omega)).1
  have hu : ∀ p : A.tower.Index, Dp (c.normalizedCoord p) ∈ normLtOneInSubalgebra (c.stageRing A.tower.numBlocks) := by
    rintro ⟨b, t⟩
    have hib : A.tieLength ≤ b.val := by omega
    obtain ⟨e0, es, hst, h0, h0L, -, hs⟩ := hstar b hib t
    have hGe : I.constantPartFn ⟨b, t⟩ c.dataPairs = (chartBlockData A R0 c Dp (κc c) b).constantPart F.valuePow t :=
      correctionTermOnData_eq_chartBlockData_G hStd hC A R0 c hc Dp (κc c) Cr hQ10 b hib t
    have hCeq : (chartBlockData A R0 c Dp (κc c) b).companionPart F.valuePow t = companionPartOf F.valuePow A.φ' (fun s => A.blockConst ⟨b, s⟩)
        (fun s => c.radius ⟨b, s⟩) (fun s => c.normalizedCoord ⟨b, s⟩) t := by
      show companionPartOf F.valuePow A.φ' (fun s => A.blockConst ⟨b, s⟩) (fun s => c.radius ⟨b, s⟩)
        ((chartBlockData A R0 c Dp (κc c) b).rescaledCoord F.valuePow) t = _
      congr 1; funext s; exact chartBlockData_u A R0 c Dp (κc c) b hF hc s
    have hC10 : F.valuePow (-A.φ') * (chartBlockData A R0 c Dp (κc c) b).companionPart F.valuePow t =
        ∑ s, companionMatrix (fun s => A.blockConst ⟨b, s⟩) t s * c.normalizedCoord ⟨b, s⟩ := by
      rw [hCeq, monomial_neg_mul_companionPartOf c.lattice F.valuePow (xpow_zero hF) (frame_xpow_add_of_mem_Lat hF c hc) A.φ' (c.radius ⟨b, t⟩)
        hφ'L _ _ _ (fun t' => by
          show c.radius ⟨b, t'⟩ = c.radius ⟨b, t⟩ + ((t' : ℕ) : ℝ) * A.φ'
          rw [hpat0 c hadm b t t', hφ'0, mul_zero, add_zero]) t]
      rfl
    have hEcl : e0 + ∑ s ∈ yIndicesBelow A b, es s ∈ AddSubmonoid.closure {z | ∃ N ∈ c.lattice,
        F.valuePow (N - A.φ') ∈ normLtOneInSubalgebra (c.stageRing 0) ∧ ∃ r ∈ c.stageRing A.tower.numBlocks, z = F.valuePow N * r} := by
      refine add_mem (AddSubmonoid.subset_closure ?_) (sum_mem fun s hsS => AddSubmonoid.subset_closure ?_)
      · obtain ⟨r, hr, rfl⟩ := h0
        refine ⟨_, h0L, ?_, r, hr, rfl⟩
        have h := (hEp.2.2.1 ⟨b, t⟩ hib).2
        rw [hphi2] at h
        exact h
      · obtain ⟨h1, h2, -⟩ := hs s hsS
        obtain ⟨r, hr, hr'⟩ := h1
        refine ⟨_, h2, ?_, r, hr, hr'⟩
        have hsS' := Finset.mem_filter.mp hsS
        have hsi : A.tieLength ≤ s.1.val := (Finset.mem_filter.mp hsS'.1).2
        have h := (hEp.2.2.2.1 ⟨b, t⟩ s hsi hsS'.2 A.tower.numBlocks le_rfl).2
        rw [hphi2, ← hsigJ] at h
        convert h using 2
        ring
    have hGm : (chartBlockData A R0 c Dp (κc c) b).constantPart F.valuePow t = 0 ∨
        ∃ γ, c.IsMonomialTimesUnit b.val γ ((chartBlockData A R0 c Dp (κc c) b).constantPart F.valuePow t) := by
      rcases hQ11 ⟨b, t⟩ hib with h | h
      · left; rw [← hGe]; exact h
      · right; rw [← hGe]; exact ⟨_, h⟩
    have hQ12 : (chartBlockData A R0 c Dp (κc c) b).constantPart F.valuePow t ≠ 0 →
        0 < addValReal ((chartBlockData A R0 c Dp (κc c) b).constantPart F.valuePow t) - A.φ' →
        F.valuePow (addValReal ((chartBlockData A R0 c Dp (κc c) b).constantPart F.valuePow t) - A.φ') ∈ normLtOneInSubalgebra (c.stageRing 0) := by
      intro hG0 _
      rw [← hGe] at hG0 ⊢
      have h := (hEp.2.2.2.2.1 ⟨b, t⟩ hib hG0).2
      rw [hphi2] at h
      exact h
    have hDu := (add_nu_u_le_nu_derivation_u hStd A c hc Dp (le_of_eq h2phi.symm) ⟨b, t⟩).2.2
    have hκR : κc c ⟨b, t⟩ ∈ c.stageRing A.tower.numBlocks :=
      mem_R_of_mem_kap A.isMaxThick.1 hc hC le_rfl (hκmem c hc c.residueField hQ6a ⟨b, t⟩)
    have h10 := xpow_neg_mul_derivative_mem_normLtOneInSubalgebra_of_decomposition A.isMaxThick.1 hc hC hO.tower_basic_facts hF hφ'L (Dp (c.normalizedCoord ⟨b, t⟩))
      ((chartBlockData A R0 c Dp (κc c) b).constantPart F.valuePow t) ((chartBlockData A R0 c Dp (κc c) b).companionPart F.valuePow t) (κc c ⟨b, t⟩)
      (e0 + ∑ s ∈ yIndicesBelow A b, es s) ⟨b, t⟩ (fun s => companionMatrix (fun s => A.blockConst ⟨b, s⟩) t s)
      (fun s => ⟨b, s⟩) b.isLt.le hst hDu hC10
      (fun s => companionMatrix_mem_of_forall_mem c.residueField (fun s => A.blockConst ⟨b, s⟩) (fun s => hcK _) t s) hκR (Or.inr hφ'0)
      hEcl hGm hQ12
    have h := h10.2.2.2
    rw [hφ'0, neg_zero, xpow_zero hF, one_mul] at h
    exact h

  have hbar : (∃ l, A.residueX l ≠ 0) ∨ ∃ j, A.residueT j ≠ 0 := by
    haveI : CharZero k := hStd.1.1
    refine (Foliation.Curves.Local.ThickTowers.residues_mem_henselizationField_and_exists_ne_zero hO.residueField_monomial_facts hO.henselization_completion_facts hO.tower_basic_facts hF D A.mapsTo_khat A.residueX A.residueT
      (fun l => ⟨(hab l).1, lt_of_lt_of_le (EReal.coe_pos.2 A.hτ) (hab l).2⟩)
      (fun j => ⟨(hbb j).1, lt_of_lt_of_le (EReal.coe_pos.2 A.hτ) (hbb j).2⟩)).2.2 ?_
    rw [← Foliation.Curves.Local.ThickTowers.derivationOrderOn_frameFieldAlgClosure_eq_min hStd.1.2.2 hF hO.valueGroup_facts hO.tower_basic_facts hC.truncations_regularLocal hC.exists_chart_meeting_requirements hC.logDerivations_free hC.monomial_phi_bounds hO.maxThickTower_facts D]
    have h := A.derivationOrderOn_tieField_eq
    rw [hi] at h
    exact h.trans (by rw [hφ0, EReal.coe_zero])

  have hThick : A.tower.IsThick F := fun p => by rw [hPost.breadth_eq p]; exact EReal.coe_ne_top _
  have hsplit : ∀ h : A.topField, ((Dsh h : A.topField) : Ω) = ((restrictDerivation A.topField Dlow h : A.topField) : Ω) + Dp h := by
    intro h
    rw [restrictDerivation_apply hDlowtop h, ← hEeq h, hDlowE, Derivation.sub_apply]
    ring
  have hQ5ok : ∀ e, ChartRequirement.IsAllowed F (A.tower.stageField F A.tower.numBlocks) (ChartRequirement.memMonomialMul I.lowPartExponent (I.lowPartCoeff e)) := by
    intro e
    have hb := le_nu_cf_frameCombination_of_index_eq_zero hStd hC hO A hi Dsh hDsh R0 hR0 η₀ hη hητ e
    refine ⟨hNΓ, mul_mem (A.tower.L_mono F (Nat.zero_le _) (xpow_mem_frameFieldAlgClosure hF (neg_mem hNΓ))) (SetLike.coe_mem _), ?_⟩
    show ‖F.valuePow (-N) * _‖ ≤ 1
    rw [norm_mul, norm_xpow hF (neg_mem hNΓ), neg_neg]
    have h1 := coe_le_nu_iff_norm_le.mp hb
    calc Real.exp N * ‖_‖ ≤ Real.exp N * Real.exp (-(A.φ + A.τ)) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ ≤ 1 := by
          rw [← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by linarith)
  have hQ5 : ∀ e, F.valuePow (-N) * ((basisCoeff A.isMaxThick.1 hR0 hC hO.tower_basic_facts (restrictDerivation A.topField Dlow) e : A.topField) : Ω)
      ∈ c.stageRing A.tower.numBlocks := by
    intro e
    have hit : ChartRequirement.memMonomialMul I.lowPartExponent (I.lowPartCoeff e) ∈ I.topLevelItems := by
      unfold RuleIngredients.topLevelItems
      exact List.mem_append_right _ (List.mem_map.2 ⟨e, Finset.mem_toList.2 (Finset.mem_univ e), rfl⟩)
    exact (RuleIngredients.holdsIn_top_of_mem_topLevelItems (I := I) hF hmI _ hit (hQ5ok e)).2.1
  have hNc : N ∈ c.lattice := I.mem_chartLattice_of_exponentInLattice_mem_baseItems hF hmI (I.mem_baseItems_of_mem_baseStaticItems (by
    unfold RuleIngredients.baseStaticItems
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_cons.2 (Or.inl rfl))))) hNΓ
  have hmE : F.valuePow (N - ∑ p, (c.radius p - R0.radius p) - 0) ∈ normLtOneInSubalgebra (c.stageRing 0) := by
    have h := (hEp.2.2.2.2.2.2.2 A.tower.numBlocks le_rfl).2
    rw [hγ0, ← hsigJ] at h
    exact h
  obtain ⟨⟨V, hV, hVG⟩, hunit⟩ := exists_isGoodLogDerivation_of_toric_split A.isMaxThick.1 hc hC hO.tower_basic_facts hF hCD hO.residueField_monomial_facts Dp h2top
    A.residueX A.residueT h2x h2t hbar hQ6a hQ6b hu R0 hR0 hThick hu0 hlat hkap Dsh (restrictDerivation A.topField Dlow) hsplit hNc
    hQ5 hmE

  have hT := A.isMaxThick.1
  obtain ⟨hθL, hθG, -⟩ := restrictDerivation_mem_lam_good_and_unit_coeff_of_toric hT hc hC hO.tower_basic_facts hF hCD hO.residueField_monomial_facts Dp h2top A.residueX A.residueT
    h2x h2t hbar hQ6a hQ6b hu
  have hc1 : ((1 : A.topField) : Ω) = 1 := rfl
  obtain ⟨V', hV', -, W, hWL, hVW⟩ := exists_isGoodLogDerivation_rescaled_split_derivation hT hc hC hO.tower_basic_facts hF R0 hR0 hThick hu0 hlat hkap Dsh
    (restrictDerivation A.topField Dlow) (restrictDerivation A.topField Dp) 1
    (fun h => by apply Subtype.ext; simp [hsplit, restrictDerivation_apply h2top])
    (monoUnit_top_one hT hc hC hF) (zero_mem _) (restrictDerivation A.topField Dp)
    (fun h => by rw [hc1, hv1, sub_zero, xpow_zero hF, one_mul]) hθL hθG hNc hQ5 hmE
  have hlowW : ∀ h : A.topField, F.valuePow (-(I.rescalingExponent c.dataPairs)) * Dlow h =
      F.valuePow (N - ∑ p, (c.radius p - R0.radius p) - 0) * ((W h : A.topField) : Ω) := by
    intro h
    have e1 := hVW h
    rw [hV' h, hc1, hv1, neg_zero, xpow_zero hF, one_mul, one_mul, restrictDerivation_apply h2top] at e1
    have e2 := hsplit h
    rw [restrictDerivation_apply hDlowtop h] at e2
    rw [hγ0, neg_zero, xpow_zero hF, one_mul]
    linear_combination e1 - e2
  have hγ'L : N - ∑ p, (c.radius p - R0.radius p) - 0 ∈ c.lattice :=
    sub_mem (sub_mem hNc (sum_mem fun p _ => sub_mem (hc.radius_mem_lattice p) (hlat (hR0.radius_mem_lattice p)))) (zero_mem _)

  have hDpDD : Dp ∈ Derivations.boundedDerivations k Ω := Submodule.subset_span (show IsBoundedDerivation Dp by
    unfold IsBoundedDerivation; rw [h2phi]; exact EReal.bot_lt_coe _)

  have hphi2' : I.rescalingExponent c.dataPairs - addValReal (1 : Ω) = A.φ' := hphi2
  have hEx : ∀ p : A.tower.Index, ∃ Er : Ω, A.tieLength ≤ p.1.val →
      Dp (c.normalizedCoord p) = (chartBlockData A R0 c Dp (κc c) p.1).constantPart F.valuePow p.2 +
          companionPartOf F.valuePow A.φ' (fun s => A.blockConst ⟨p.1, s⟩) (fun s => c.radius ⟨p.1, s⟩)
            (fun s => c.normalizedCoord ⟨p.1, s⟩) p.2 - κc c p * c.normalizedCoord p + Er ∧
      Er ∈ AddSubmonoid.closure {z | ∃ N ∈ c.lattice, A.φ' + adaptedMinMu A / 2 < N ∧
        F.valuePow (N - (I.rescalingExponent c.dataPairs - addValReal (1 : Ω))) ∈ normLtOneInSubalgebra (c.stageRing 0) ∧ ∃ r ∈ c.stageRing A.tower.numBlocks, z = F.valuePow N * r} ∧
      ∃ m ∈ normLtOneInSubalgebra (c.stageRing A.tower.numBlocks), Er = F.valuePow (I.rescalingExponent c.dataPairs - addValReal (1 : Ω)) * m := by
    rintro ⟨b, t⟩
    have hib : A.tieLength ≤ b.val := by omega
    obtain ⟨e0, es, hst, h0, h0L, h0μ, hs⟩ := hstar b hib t
    refine ⟨e0 + ∑ s ∈ yIndicesBelow A b, es s, fun _ => ?_⟩
    rw [hphi2']
    have hCeq : (chartBlockData A R0 c Dp (κc c) b).companionPart F.valuePow t = companionPartOf F.valuePow A.φ' (fun s => A.blockConst ⟨b, s⟩)
        (fun s => c.radius ⟨b, s⟩) (fun s => c.normalizedCoord ⟨b, s⟩) t := by
      show companionPartOf F.valuePow A.φ' (fun s => A.blockConst ⟨b, s⟩) (fun s => c.radius ⟨b, s⟩)
        ((chartBlockData A R0 c Dp (κc c) b).rescaledCoord F.valuePow) t = _
      congr 1; funext s; exact chartBlockData_u A R0 c Dp (κc c) b hF hc s
    have hEcl' : e0 + ∑ s ∈ yIndicesBelow A b, es s ∈ AddSubmonoid.closure {z | ∃ N ∈ c.lattice,
        A.φ' + adaptedMinMu A / 2 < N ∧ F.valuePow (N - A.φ') ∈ normLtOneInSubalgebra (c.stageRing 0) ∧ ∃ r ∈ c.stageRing A.tower.numBlocks, z = F.valuePow N * r} := by
      refine add_mem (AddSubmonoid.subset_closure ?_) (sum_mem fun s hsS => AddSubmonoid.subset_closure ?_)
      · obtain ⟨r, hr, rfl⟩ := h0
        refine ⟨_, h0L, h0μ, ?_, r, hr, rfl⟩
        have h := (hEp.2.2.1 ⟨b, t⟩ hib).2
        rw [hphi2] at h
        exact h
      · obtain ⟨h1, h2, h3⟩ := hs s hsS
        obtain ⟨r, hr, hr'⟩ := h1
        refine ⟨_, h2, h3, ?_, r, hr, hr'⟩
        have hsS' := Finset.mem_filter.mp hsS
        have hsi : A.tieLength ≤ s.1.val := (Finset.mem_filter.mp hsS'.1).2
        have h := (hEp.2.2.2.1 ⟨b, t⟩ s hsi hsS'.2 A.tower.numBlocks le_rfl).2
        rw [hphi2, ← hsigJ] at h
        convert h using 2
        ring
    have hEw : e0 + ∑ s ∈ yIndicesBelow A b, es s ∈ AddSubmonoid.closure {z | ∃ N ∈ c.lattice,
        F.valuePow (N - A.φ') ∈ normLtOneInSubalgebra (c.stageRing 0) ∧ ∃ r ∈ c.stageRing A.tower.numBlocks, z = F.valuePow N * r} :=
      AddSubmonoid.closure_mono (by rintro z ⟨N, hN, -, hx, r, hr, hz⟩; exact ⟨N, hN, hx, r, hr, hz⟩) hEcl'
    have hEm := mem_normLtOneInSubalgebra_of_mem_smallMonomialSpan hT hc hC hO.tower_basic_facts (xpow_neg_mul_mem_smallMonomialSpan_of_mem_closure hT hc hC hF hφ'L hEw)
    rw [hφ'0, neg_zero, xpow_zero hF, one_mul] at hEm
    refine ⟨?_, hEcl', _, hEm, ?_⟩
    · rw [hst, hCeq]
    · rw [hφ'0, xpow_zero hF, one_mul]
  choose Er hEr using hEx
  refine ⟨c, I.rescalingExponent c.dataPairs, ⟨hc, hγΓ, hγlat, hγ1, hγ2, hmQ, ⟨V, fun h => by rw [hV h, hγ0], hVG⟩,
      fun _ => ⟨hγ0, unit_coeff_clause_with_ne_zero Dsh hunit⟩, fun h => absurd h (by omega)⟩,
    R0, η₀, Dlow, Dp, 1,
    hmu, heps, hmuτ, hR0, hη, hη0, hηlt, hητ, hlat, hkap, hu0,
    rfl, fun _ => ⟨rfl, rfl⟩, fun h => absurd h (by omega),
    hDlowtop, h2top, one_mem _, fun h => by rw [one_mul, hsplit h, restrictDerivation_apply hDlowtop h],
    one_ne_zero, monoUnit_top_one hT hc hC hF, ?_,
    ⟨N - ∑ p, (c.radius p - R0.radius p) - 0, hγ'L, hmE, W, hWL, hlowW⟩,
    hDpDD, h2L, h2phi, h2DDL, h2stab, fun h => absurd h (by omega), fun _ => ⟨h2x, h2t⟩, h2H,
    ⟨κc c, fun p => (chartBlockData A R0 c Dp (κc c) p.1).constantPart F.valuePow p.2, Er, ?_⟩,
    fun _ b _ t t' => by rw [hpat0 c hadm b t t', hφ'0]; ring,
    fun h => absurd h (by omega), fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
  ·
    rw [hφ0, hφ'0, sub_zero]
    simp [addVal]
  · rintro ⟨b, t⟩ hib
    obtain ⟨hE1, hE2, hE3⟩ := hEr ⟨b, t⟩ hib
    have hGe : I.constantPartFn ⟨b, t⟩ c.dataPairs = (chartBlockData A R0 c Dp (κc c) b).constantPart F.valuePow t :=
      correctionTermOnData_eq_chartBlockData_G hStd hC A R0 c hc Dp (κc c) Cr hQ10 b hib t
    refine ⟨⟨hκc c hc _, fun h => absurd h (by omega), fun _ => hκmem c hc (residueCoordAlgClosure F) (fun i => (hab i).1) _⟩,
      hE1, rfl, ?_, ?_, hE2, hE3⟩
    · show (chartBlockData A R0 c Dp (κc c) b).constantPart F.valuePow t ∈ A.tower.stageField F b
      rw [← hGe]; exact hGmem c hc hadm hmI ⟨b, t⟩ hib
    · show (chartBlockData A R0 c Dp (κc c) b).constantPart F.valuePow t = 0 ∨
        (c.IsMonomialTimesUnit b.val (addValReal ((chartBlockData A R0 c Dp (κc c) b).constantPart F.valuePow t)) ((chartBlockData A R0 c Dp (κc c) b).constantPart F.valuePow t) ∧
          A.φ' < addValReal ((chartBlockData A R0 c Dp (κc c) b).constantPart F.valuePow t) ∧
          F.valuePow (addValReal ((chartBlockData A R0 c Dp (κc c) b).constantPart F.valuePow t) - (I.rescalingExponent c.dataPairs - addValReal (1 : Ω))) ∈ normLtOneInSubalgebra (c.stageRing 0))
      rw [← hGe]
      rcases hQ11 ⟨b, t⟩ hib with h | h
      · exact Or.inl h
      · refine Or.inr ⟨h, hGval c hc hadm hmI ⟨b, t⟩ hib h.1, ?_⟩

        exact (hEp.2.2.2.2.1 ⟨b, t⟩ hib h.1).2

end Case0
end Foliation.Curves.Local.ThickTowers
