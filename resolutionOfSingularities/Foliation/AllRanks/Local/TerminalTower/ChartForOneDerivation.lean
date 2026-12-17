import Foliation.AllRanks.Local.TerminalTower.ChartNormalFormCriteria
import Foliation.Curves.Local.ThickTowers.AdmissibleChartExists
import Foliation.Curves.Local.ThickTowers.AdaptedChartConclusion
import Foliation.Curves.Local.ThickTowers.StandardSettingFacts

open Foliation.Curves.Local.Derivations Finset

universe u

namespace Foliation.AllRanks.Local.TerminalTower

open Curves.Local.ThickTowers

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def latticeMemRule {T : BlockTower Ω} (γ : ℝ) : RequirementRules T :=
  ⟨fun _ _ => ∅, fun j _ => if j = 0 then {γ} else ∅, fun _ _ => ∅, fun _ _ => ∅⟩

theorem latticeMemRule_isAdmissible {K : IntermediateField k Ω} (F : MonomialFrame K) {T : BlockTower Ω} {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) :
    (latticeMemRule (T := T) γ).IsAdmissible F := by
  refine ⟨fun j => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro j d z hz; simp [latticeMemRule] at hz
  · intro j d e he
    simp only [latticeMemRule] at he
    split_ifs at he
    · rw [Finset.mem_singleton] at he; rw [he]; exact hγ
    · simp at he
  · intro j d e he; simp [latticeMemRule] at he
  · intro j d z hz; simp [latticeMemRule] at hz

theorem latticeMemRule_meets {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω} {γ : ℝ} {c : TowerChart F T}
    (h : (latticeMemRule (T := T) γ).Meets c) : γ ∈ c.lattice :=
  (h 0 (Nat.zero_le _)).2.1 γ (by simp [latticeMemRule])

variable {K : IntermediateField k Ω}

theorem existsRulesForNormalForm_of_sharpSplittingEstimates (F : MonomialFrame K) (hS123 : SharpSplittingEstimates K F) : ExistsRulesForNormalForm K F := by
  intro hStd ρ gam D0 abar bbar hD A hA R0 hR0 hR0η i Dsh hDsh
  classical
  have hC := chartFacts_of_std K F hStd
  have hO := omegaFacts_of_std K F hStd
  have hCD := chartDerivedFacts_of_std K F hStd
  have hF : F.IsMonomialFrame := hStd.2
  have := charZero_of_std hStd
  have hΓ : divisibleValueGroup K ≠ ⊥ := divisibleValueGroup_ne_bot_of_isStandardSetup hStd.1
  set η₀ : ℝ := R0.totalGap.toReal with hη₀def
  have hη : R0.totalGap = (η₀ : EReal) := eta_eq_coe_toReal_of_thick A.maxThick.2.1 R0
  have hηlt : η₀ < A.etaBound := by rw [hη] at hR0η; exact EReal.coe_lt_coe_iff.mp hR0η
  obtain ⟨hmu, heps, hmuτ, hη0, hgap, hextDD, hext, hphiE, hDpDD, h2top, h2L, h2x, h2t, h2phi, h2DDL, h2stab,
    h2H, h3⟩ := hS123 hStd ρ gam D0 abar bbar hD A hA R0 hR0 η₀ hη hηlt i Dsh hDsh
  set E := A.extendDerivation Dsh with hEdef
  set Dp := A.splittingBy R0 i Dsh with hDpdef
  have hEtop : ∀ a ∈ A.topField, E a ∈ A.topField := fun a ha => by
    have := hext ⟨a, ha⟩; simp only at this; rw [this]; exact (Dsh ⟨a, ha⟩).2

  set Dlow : Derivation k Ω Ω := lowPartNoTie R0 (abar i) (bbar i) E with hDlow
  have hDlowE : Dlow = E - Dp := by
    rw [hDlow, hDpdef]; unfold TerminalTowerSystem.splittingBy splitDerivationNoTie; rw [← hEdef, sub_sub_cancel]
  have hDlowtop : ∀ a ∈ A.topField, Dlow a ∈ A.topField := fun a ha => by
    rw [hDlowE, Derivation.sub_apply]; exact sub_mem (hEtop a ha) (h2top a ha)

  let Ai : RescaledTowerData F := ⟨A.tower, A.maxThick, A.coeff i, A.coeff_mem_residueCoordAlgClosure i⟩
  have hrM : ∀ p, residualElem Ai R0 Dp p = A.residual R0 i Dp p := fun p => rfl

  set μ := A.muMin with hμ
  have hηmu : η₀ < μ / 10 := lt_of_lt_of_le hηlt (min_le_right _ _)
  have hbreal : ∀ p : A.tower.Index, A.tower.breadthAt F p = (((A.tower.breadthAt F p).toReal : ℝ) : EReal) := fun p => b_eq_coe_toReal Ai p
  have hgapR : ∀ p : A.tower.Index, (A.tower.breadthAt F p).toReal - η₀ ≤ R0.radius p := fun p => by
    have h := (hgap p).1
    rw [hbreal p, ← EReal.coe_sub, EReal.coe_le_coe_iff] at h
    exact h
  have hη0p : ∀ p : A.tower.Index, 0 < η₀ := fun p => by
    have := rho_lt_toReal_b hO.tower_basic_facts Ai R0 hR0 p
    linarith [hgapR p]
  have hNp : ∀ p : A.tower.Index, ∃ N : ℝ, N ∈ divisibleValueGroup K ∧
      (A.tower.breadthAt F p).toReal + 0 + μ - 2 * η₀ < N ∧ N ≤ (A.tower.breadthAt F p).toReal + 0 + μ - η₀ :=
    fun p => exists_mem_divisibleValueGroup_Ioc hΓ (by linarith [hη0p p])
  choose Np hNpΓ hNp1 hNp2 using hNp
  obtain ⟨N, hNΓ, hN1, hN2⟩ := exists_mem_divisibleValueGroup_Ioc hΓ (show 0 + 3 * A.τ / 4 < 0 + A.τ by linarith [A.hτ])
  have hCx : ∀ h : Ω, ∃ C : ℝ, C ∈ divisibleValueGroup K ∧ Max.max 0 (-addValReal h) < C ∧ C ≤ Max.max 0 (-addValReal h) + 1 :=
    fun h => exists_mem_divisibleValueGroup_Ioc hΓ (by linarith)
  choose Cx hCxΓ hCx1 hCx2 using hCx
  obtain ⟨kapGen, hkapGen⟩ := hR0.isBaseChart.residueField_fg
  set bR : A.tower.Index → ℝ := fun p => (A.tower.breadthAt F p).toReal with hbRdef
  set Cr : A.tower.Index → ℝ := fun p => Cx (residualElem Ai R0 Dp p) with hCrdef
  set G := rescaledLeadingTerm Ai R0 Dp Cr with hGdef
  have hGdep : ∀ p, DependsOnlyAbove p.1.val (G p) := rescaledLeadingTerm_dependsOnlyAbove Ai R0 Dp Cr
  let I : RuleIngredients F A.tower :=
    { tieCount := 0, baseChart := R0, η0 := η₀, φ := 0, φ' := 0, τ := A.τ, μ := μ, exponentMargin := 1, coeffsVanish := false,
      breadth := bR, β := A.β, remainderExponent := Np,
      remainderDeriv := fun p p' => basisDerivationExtension R0 (.inr (.inr p')) (residualElem Ai R0 Dp p),
      remainder := residualElem Ai R0 Dp, coordDeriv := fun p => Dp (chartRemainder R0 p),
      remainderPoleBound := Cr, coordDerivPoleBound := fun p => Cx (Dp (chartRemainder R0 p)), centrePoleBound := fun p => Cx (R0.center p),
      splitFactor := 1, lowPartExponent := N,
      lowPartCoeff := fun e => ((basisCoeff A.maxThick.1 hR0 hC hO.tower_basic_facts (restrictDerivation A.topField Dlow) e : A.topField) : Ω),
      constants := (univ : Finset (Σ p : A.tower.Index, Fin (A.tower.blockLen p.1))).image (fun ps => A.coeff i ps.1 ps.2) ∪
        univ.image (abar i) ∪ univ.image (bbar i),
      residueGenerators := kapGen, constantPartFn := G }
  have hv1 : addValReal (1 : Ω) = 0 := by simp [addValReal]
  have hPost : I.NumericFacts :=
    { baseChart_eta := hη
      eta_lt_mu_div_ten := hηmu
      mu_pos := hmu
      mu_le_tau_div_four := hmuτ
      remainderExponent_mem := fun p _ => hNpΓ p
      remainderExponent_gt := fun p _ => hNp1 p
      lowPartExponent_mem := hNΓ
      lowPartExponent_gt := hN1
      splitFactor_val_add := by simp only [I]; rw [hv1]; ring
      splitFactor_val_mem := by simp only [I]; rw [hv1]; exact zero_mem _
      tie_breadth_eq := fun p hp => by simp only [I] at hp; omega
      tie_block_singleton := fun h => by simp [I] at h
      phi_mem_of_not_coeffsVanish := fun _ => zero_mem _
      breadth_eq_add_mul := fun p _ => by
                        have h := A.breadth_eq p
                        simp only [I, hbRdef]; rw [h]; simp
      breadth_eq := fun p => hbreal p
      baseChart_gap_le := hgapR
      exponentMargin_pos := one_pos
      tau_pos := A.hτ }
  have hQ3 : ∀ p : A.tower.Index, I.tieCount ≤ p.1.val → ChartRequirement.IsAllowed F (A.tower.stageField F A.tower.numBlocks) (ChartRequirement.boundedPole (I.remainderPoleBound p) (I.remainder p)) := by
    intro p _
    obtain ⟨hr, -, -⟩ := h3 p
    have hCΓ := hCxΓ (residualElem Ai R0 Dp p)
    refine ⟨hCΓ, (hCx1 _).le, mul_mem (A.tower.L_mono F (Nat.zero_le _) (xpow_mem_frameFieldAlgClosure hF hCΓ)) hr, ?_⟩
    show ‖F.valuePow (Cx (residualElem Ai R0 Dp p)) * residualElem Ai R0 Dp p‖ ≤ 1
    by_cases h0 : residualElem Ai R0 Dp p = 0
    · rw [h0, mul_zero, norm_zero]; exact zero_le_one
    · rw [norm_mul, Curves.Local.ThickTowers.norm_xpow hF hCΓ]
      have h1 : -addValReal (residualElem Ai R0 Dp p) ≤ Cx (residualElem Ai R0 Dp p) := le_trans (le_max_right _ _) (hCx1 _).le
      have h2 : ‖residualElem Ai R0 Dp p‖ = Real.exp (-addValReal (residualElem Ai R0 Dp p)) := by
        simp only [addValReal, neg_neg]; rw [Real.exp_log (norm_pos_iff.mpr h0)]
      rw [h2, ← Real.exp_add]
      exact Real.exp_le_one_iff.mpr (by linarith)

  have hgap0 : ∀ p, I.breadth p - I.η0 ≤ I.baseChart.radius p := hgapR
  have hSH : ∀ c : TowerChart F A.tower, c.IsTowerChart → (∀ b, c.blockData b ∈ I.admissibleData b c.dataPairs) →
      (toPrimitiveRules F I.requirementRules).Meets c →
      (∀ p, Np p ∈ c.lattice) ∧ (∀ p, I.centreDivisibilityExponent c.dataPairs p ∈ c.lattice) ∧
      (∀ p : A.tower.Index, 0 ≤ p.1.val → ∀ p' : A.tower.Index, p.1.val ≤ p'.1.val →
        F.valuePow (-Np p) * basisDerivationExtension R0 (.inr (.inr p')) (residualElem Ai R0 Dp p) ∈ c.stageRing A.tower.numBlocks) ∧
      (∀ p : A.tower.Index, c.center p - R0.center p ∈ monomialMulSet F.valuePow (c.stageRing p.1.val).toSubring (I.centreDivisibilityExponent c.dataPairs p)) ∧
      (∀ p : A.tower.Index, F.valuePow (c.radius p - R0.radius p) ∈ c.stageRing 0) ∧
      (∀ p : A.tower.Index, F.valuePow (I.centreDivisibilityExponent c.dataPairs p - R0.radius p) ∈ c.stageRing 0) ∧
      (∀ p : A.tower.Index, 0 ≤ p.1.val → A.tower.breadthAt F p - (η₀ : EReal) < ((I.centreDivisibilityExponent c.dataPairs p : ℝ) : EReal)) := by
    intro c hc hadm hm
    refine ⟨fun p => ?_, fun p => ?_, fun p hp p' hp' => ?_, fun p => ?_, fun p => ?_, fun p => ?_, fun p hp => ?_⟩
    · have h := I.mem_chartLattice_of_exponentInLattice_mem_baseItems hF hm (I.mem_baseItems_of_mem_baseIndexItems p (I.mem_baseIndexItems_of_mem_baseCoordItems (show I.tieCount ≤ p.1.val from Nat.zero_le _)
        (by simp [RuleIngredients.baseCoordItems]))) (hPost.remainderExponent_mem p (Nat.zero_le _))
      simpa [I] using h
    · exact I.mem_chartLattice_of_exponentInLattice_mem_baseItems hF hm (I.mem_baseItems_of_mem_baseIndexItems p (by simp [RuleIngredients.baseIndexItems]))
        (I.centreDivisibilityExponent_spec hc hadm hΓ hR0 hgap0 p).1
    · have hit : ChartRequirement.memMonomialMul (I.remainderExponent p) (I.remainderDeriv p p') ∈ I.topLevelItems := by
        unfold RuleIngredients.topLevelItems
        refine List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, RuleIngredients.mem_indexList p, ?_⟩))
        rw [if_pos (show I.tieCount ≤ p.1.val from Nat.zero_le _)]
        refine List.mem_append_left _ (List.mem_flatMap.2 ⟨p', RuleIngredients.mem_indexList p', ?_⟩)
        rw [if_pos hp']; simp
      obtain ⟨hr, -, hcl⟩ := h3 p
      have hNpp : I.remainderExponent p = Np p := rfl
      have hdr : I.remainderDeriv p p' = ((R0.basisDerivation (.inr (.inr p')) ⟨residualElem Ai R0 Dp p, hr⟩ : A.topField) : Ω) :=
        (basisDerivationExtension_mem_boundedDerivations_and_extends hO.maxThickTower_facts A.maxThick R0 _).2 ⟨residualElem Ai R0 Dp p, hr⟩
      have hν : ((Np p : ℝ) : EReal) ≤ addVal (I.remainderDeriv p p') := by
        rw [hdr]
        refine le_trans ?_ (hcl p' hp')
        rw [hbreal p, ← EReal.coe_add, EReal.coe_le_coe_iff]
        linarith [hNp2 p]
      have hok : ChartRequirement.IsAllowed F (A.tower.stageField F A.tower.numBlocks) (ChartRequirement.memMonomialMul (I.remainderExponent p) (I.remainderDeriv p p')) := by
        rw [hNpp]
        refine ⟨hNpΓ p, ?_, ?_⟩
        · refine mul_mem (A.tower.L_mono F (Nat.zero_le _) (xpow_mem_frameFieldAlgClosure hF (neg_mem (hNpΓ p)))) ?_
          rw [hdr]; exact SetLike.coe_mem _
        · rw [norm_mul, Curves.Local.ThickTowers.norm_xpow hF (neg_mem (hNpΓ p)), neg_neg]
          have := (coe_le_nu_iff' _ _).1 hν
          calc Real.exp (Np p) * ‖I.remainderDeriv p p'‖ ≤ Real.exp (Np p) * Real.exp (-Np p) :=
                mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
            _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hs := RuleIngredients.holdsIn_top_of_mem_topLevelItems (I := I) hF hm _ hit hok
      exact hs.2.1
    · obtain ⟨hN'Γ, hlo, hle⟩ := I.centreDivisibilityExponent_spec hc hadm hΓ hR0 hgap0 p
      have haL : I.centreOffset c.dataPairs p ∈ A.tower.stageField F p.1 := sub_mem (hc.isBlockData p.1 p.2).1 (hR0.isBlockData p.1 p.2).1
      have hxL : F.valuePow (-I.centreDivisibilityExponent c.dataPairs p) ∈ A.tower.stageField F p.1 :=
        A.tower.L_mono F (Nat.zero_le _) (xpow_mem_frameFieldAlgClosure hF ((divisibleValueGroup K).neg_mem hN'Γ))
      have hnorm : ‖F.valuePow (-I.centreDivisibilityExponent c.dataPairs p) * I.centreOffset c.dataPairs p‖ ≤ 1 := by
        rw [norm_mul, Curves.Local.ThickTowers.norm_xpow hF ((divisibleValueGroup K).neg_mem hN'Γ), neg_neg]
        have := (coe_le_nu_iff' _ _).1 hle
        calc Real.exp (I.centreDivisibilityExponent c.dataPairs p) * ‖I.centreOffset c.dataPairs p‖ ≤ Real.exp (I.centreDivisibilityExponent c.dataPairs p) * Real.exp (-I.centreDivisibilityExponent c.dataPairs p) :=
              mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have hit9 : ChartRequirement.memMonomialMul (I.centreDivisibilityExponent c.dataPairs p) (I.centreOffset c.dataPairs p) ∈ I.requirementRules p.1.val c.dataPairs :=
        I.mem_chartRequirementRules_of_mem_indexItems p rfl (by simp [RuleIngredients.indexItems])
      have hs9 : c.MemMonomialMul p.1.val (I.centreDivisibilityExponent c.dataPairs p) (I.centreOffset c.dataPairs p) :=
        holdsIn_of_meets_toPrimitiveRules hF I.requirementRules c hm (le_of_lt p.1.2) hit9 ⟨hN'Γ, mul_mem hxL haL, hnorm⟩
      have hxm := frame_xpow_add_of_mem_Lat hF c hc
      rw [mem_monomialMulSet_iff c.lattice F.valuePow (frame_xpow_zero hF) hxm _ hs9.1]
      exact hs9.2.1
    · by_cases he : c.radius p = R0.radius p
      · rw [he, sub_self, frame_xpow_zero hF]; exact (c.stageRing 0).one_mem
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
      rw [hbreal p, ← EReal.coe_sub, EReal.coe_lt_coe_iff]
      exact lt_of_le_of_lt h1 hlo
  have hQ3Rx : ∀ c : TowerChart F A.tower, c.IsTowerChart → (toPrimitiveRules F I.requirementRules).Meets c →
      ∀ p : A.tower.Index, 0 ≤ p.1.val → residualElem Ai R0 Dp p ∈ c.ringLocalizedMonomial A.tower.numBlocks := by
    intro c hc hm p hp
    have hit : ChartRequirement.boundedPole (I.remainderPoleBound p) (I.remainder p) ∈ I.topLevelItems := by
      unfold RuleIngredients.topLevelItems
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, RuleIngredients.mem_indexList p, ?_⟩))
      rw [if_pos (show I.tieCount ≤ p.1.val from Nat.zero_le _)]; simp
    obtain ⟨-, hx, hCl⟩ := RuleIngredients.holdsIn_top_of_mem_topLevelItems (I := I) hF hm _ hit (hQ3 p (Nat.zero_le _))
    exact mem_Rx_of_xpow_mul_mem hF A.maxThick.1 hC hc hCl hx
  have hGmem : ∀ c : TowerChart F A.tower, c.IsTowerChart → (∀ b, c.blockData b ∈ I.admissibleData b c.dataPairs) →
      (toPrimitiveRules F I.requirementRules).Meets c → ∀ p : A.tower.Index, I.tieCount ≤ p.1.val → I.constantPartFn p c.dataPairs ∈ A.tower.stageField F p.1 := by
    intro c hc hadm hm p hp
    exact rescaledLeadingTerm_mem_level hStd hC hO hCD Ai R0 c hR0 hc Dp h2L Cr
      (RuleIngredients.xpow_mul_evalAlong_remainder_mem_chart (I := I) hF A.maxThick.1 hc hm hC.eval_dynamic hQ3) p hp

  have hpat0 : ∀ c : TowerChart F A.tower, (∀ b, c.blockData b ∈ I.admissibleData b c.dataPairs) →
      ∀ (b : Fin A.tower.numBlocks) (t t' : Fin (A.tower.blockLen b)), c.radius ⟨b, t'⟩ = c.radius ⟨b, t⟩ := by
    intro c hadm b t t'
    have hA := (hadm b).2.2.1 (by simp only [I]; omega)
    simp only [I, Bool.false_eq_true, if_false, mul_zero, sub_zero] at hA
    exact hA t t'

  set κc : TowerChart F A.tower → A.tower.Index → Ω := fun c p => Dp (F.valuePow (c.radius p)) / F.valuePow (c.radius p) with hκcdef
  have hκc : ∀ c : TowerChart F A.tower, c.IsTowerChart → ∀ p : A.tower.Index,
      Dp (F.valuePow (c.radius p)) = κc c p * F.valuePow (c.radius p) := by
    intro c hc p
    have hne : F.valuePow (c.radius p) ≠ 0 := hF.valuePow_ne_zero _ (hc.isBlockData p.1 p.2).2.1
    show Dp (F.valuePow (c.radius p)) = Dp (F.valuePow (c.radius p)) / F.valuePow (c.radius p) * F.valuePow (c.radius p)
    rw [div_mul_cancel₀ _ hne]
  have hκmem : ∀ c : TowerChart F A.tower, c.IsTowerChart → ∀ (L : IntermediateField k Ω), (∀ l, abar i l ∈ L) →
      ∀ p : A.tower.Index, κc c p ∈ L := by
    intro c hc L hL p
    obtain ⟨β, hβ, hβe⟩ := exists_logDeriv_mem_of_derivation_xpow hF Dp L (abar i) hL h2x (c.radius p) (hc.isBlockData p.1 p.2).2.1
    have hne : F.valuePow (c.radius p) ≠ 0 := hF.valuePow_ne_zero _ (hc.isBlockData p.1 p.2).2.1
    have : κc c p = β := by
      show Dp (F.valuePow (c.radius p)) / F.valuePow (c.radius p) = β
      rw [hβe]; field_simp
    rw [this]; exact hβ
  have hκnorm : ∀ c : TowerChart F A.tower, c.IsTowerChart → ∀ p : A.tower.Index, ‖κc c p‖ ≤ 1 := by
    intro c hc p
    have hk := hκmem c hc (residueCoordAlgClosure F) (fun l => (hD.logDerivResidue_spec i l).1) p
    by_cases h0 : κc c p = 0
    · rw [h0, norm_zero]; exact zero_le_one
    · exact le_of_eq (hO.residueField_monomial_facts.1 _ hk h0)
  have hQ2b : ∀ p : A.tower.Index, Ai.numTieBlocks ≤ p.1.val →
      Ai.tower.breadthAt F p + ((Ai.phiBound + μ - 2 * η₀ : ℝ) : EReal) < ((Np p : ℝ) : EReal) := fun p _ => by
    show A.tower.breadthAt F p + ((0 + μ - 2 * η₀ : ℝ) : EReal) < ((Np p : ℝ) : EReal)
    rw [hbreal p, ← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith [hNp1 p]
  have hGval : ∀ c : TowerChart F A.tower, c.IsTowerChart → (∀ b, c.blockData b ∈ I.admissibleData b c.dataPairs) →
      (toPrimitiveRules F I.requirementRules).Meets c →
      ∀ p : A.tower.Index, I.tieCount ≤ p.1.val → I.constantPartFn p c.dataPairs ≠ 0 → I.φ' < addValReal (I.constantPartFn p c.dataPairs) := by
    intro c hc hadm hm p hp
    obtain ⟨⟨b, hb⟩, t⟩ := p
    have hQ10 := RuleIngredients.xpow_mul_evalAlong_remainder_mem_chart (I := I) hF A.maxThick.1 hc hm hC.eval_dynamic hQ3
    have hGe : I.constantPartFn ⟨⟨b, hb⟩, t⟩ c.dataPairs = (blockDataOfChart Ai R0 c Dp (κc c) ⟨b, hb⟩).leadingTerm F.valuePow t :=
      rescaledLeadingTerm_eq hStd hC Ai R0 c hc Dp (κc c) Cr hQ10 ⟨b, hb⟩ (Nat.zero_le _) t
    obtain ⟨-, hlat', hkap'⟩ := I.baseChart_coord_mem_and_lattice_le hPost hF hΓ hR0 hc hadm hm hkapGen
    have hSc := hSH c hc hadm hm
    rw [hGe]
    exact rescaledLeadingTerm_eq_zero_or_nu_gt hStd hC hO hCD Ai R0 c hR0 hc hη hmu hηmu Dp h2top h2phi (κc c) (fun p _ => hκc c hc p)
      hlat' hkap' Np (I.centreDivisibilityExponent c.dataPairs) hSc.1 hSc.2.1 hSc.2.2.1 hQ2b
      (hQ3Rx c hc hm) hSc.2.2.2.1 hSc.2.2.2.2.1 hSc.2.2.2.2.2.1 hSc.2.2.2.2.2.2 ⟨b, hb⟩ (Nat.zero_le _) t
      (phiBound_lt_nu_blockCoupling hStd hO Ai R0 c hc Dp (κc c) ⟨b, hb⟩ (hpat0 c hadm ⟨b, hb⟩) t)
      (lt_nu_mul_chart_u hF c hc _ (Or.inr ⟨rfl, hκnorm c hc _⟩))

  let Qi : RequirementRules A.tower := (toPrimitiveRules F I.requirementRules).union (latticeMemRule (gam i))
  have hQi : Qi.IsAdmissible F :=
    isAdmissible_union (toPrimitiveRules_isAdmissible _ (I.dependsOnlyAbove_chartRequirementRules hGdep)) (latticeMemRule_isAdmissible F (hD.exponent_mem_divisibleValueGroup i))
  refine ⟨Qi, hQi, fun c hc hadm0 hm => ?_⟩
  obtain ⟨hmI, hmg⟩ := meets_and_of_meets_union hm
  have hadm : ∀ b, c.blockData b ∈ I.admissibleData b c.dataPairs := fun b => by
    obtain ⟨h1, h2, h3'⟩ := hadm0 b
    refine ⟨h1, h2, fun _ => ?_, fun h => by simp [I] at h⟩
    simp only [I, Bool.false_eq_true, if_false, mul_zero, sub_zero]
    intro t t'; exact h3' t t'
  obtain ⟨hu0, hlat, hkap⟩ := I.baseChart_coord_mem_and_lattice_le hPost hF hΓ hR0 hc hadm hmI hkapGen
  have hEp := RuleIngredients.positiveExponentsInMaxIdeal hPost hF hΓ A.maxThick.1 hR0 hc hadm hmI hC.lattice_change_of_chart hkapGen hO.valueGroup_facts
    (hGval c hc hadm hmI)
  have hQ10 := RuleIngredients.xpow_mul_evalAlong_remainder_mem_chart (I := I) hF A.maxThick.1 hc hmI hC.eval_dynamic hQ3
  have hQ11 := RuleIngredients.constantPartFn_eq_zero_or_monoUnit (I := I) hF hmI hO.valueGroup_facts (hGmem c hc hadm hmI)
  have hγ0 : I.rescalingExponent c.dataPairs = 0 := by simp [RuleIngredients.rescalingExponent, I]
  have hphi2 : I.rescaledSplitOrder c.dataPairs = 0 := by
    show I.rescalingExponent c.dataPairs - addValReal (1 : Ω) = 0
    rw [hγ0, hv1]; ring
  have hSc := hSH c hc hadm hmI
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
  have hQ6a : ∀ l, abar i l ∈ c.residueField := fun l => hkapc _ (by simp [I]) (hD.logDerivResidue_spec i l).1
  have hQ6b : ∀ q, bbar i q ∈ c.residueField := fun q => hkapc _ (by simp [I]) (hD.derivResidue_spec i q).1
  have hcK : ∀ (p : A.tower.Index) (s : Fin (A.tower.blockLen p.1)), A.coeff i p s ∈ c.residueField := fun p s =>
    hkapc _ (by simp only [I]; exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image.2 ⟨⟨p, s⟩, Finset.mem_univ _, rfl⟩))) (A.coeff_mem_residueCoordAlgClosure i p s)

  have hu : ∀ p : A.tower.Index, Dp (c.normalizedCoord p) ∈ normLtOneInSubalgebra (c.stageRing A.tower.numBlocks) := by
    rintro ⟨b, t⟩
    obtain ⟨e0, es, hst, h0, h0L, -, hs⟩ := starFormula_chart hStd hC hO hCD Ai R0 c hR0 hc hη hmu hηmu Dp
      h2top (κc c) (fun p _ => hκc c hc p) hlat hkap Np (I.centreDivisibilityExponent c.dataPairs) hSc.1 hSc.2.1 hSc.2.2.1 hQ2b
      (hQ3Rx c hc hmI) hSc.2.2.2.1 hSc.2.2.2.2.1 hSc.2.2.2.2.2.1 hSc.2.2.2.2.2.2 b (Nat.zero_le _) t
    have hGe : I.constantPartFn ⟨b, t⟩ c.dataPairs = (blockDataOfChart Ai R0 c Dp (κc c) b).leadingTerm F.valuePow t :=
      rescaledLeadingTerm_eq hStd hC Ai R0 c hc Dp (κc c) Cr hQ10 b (Nat.zero_le _) t
    have hC10 : F.valuePow (-0) * (blockDataOfChart Ai R0 c Dp (κc c) b).coupling F.valuePow t =
        ∑ s, A.coeff i ⟨b, t⟩ s * c.normalizedCoord ⟨b, s⟩ := by
      rw [neg_zero, frame_xpow_zero hF, one_mul]
      show blockCoupling F.valuePow (fun t s => A.coeff i ⟨b, t⟩ s) (fun s => c.radius ⟨b, s⟩)
        ((blockDataOfChart Ai R0 c Dp (κc c) b).rescaledCoord F.valuePow) t = _
      refine Eq.trans (blockCoupling_of_equal_exponents F.valuePow (frame_xpow_zero hF) (fun t s => A.coeff i ⟨b, t⟩ s)
        (fun s => c.radius ⟨b, s⟩) _ (hpat0 c hadm b) t) ?_
      exact sum_congr rfl fun s _ => by rw [blockDataOfChart_coord Ai R0 c Dp (κc c) b hF hc s]
    have hEcl : e0 + ∑ s ∈ indicesBelow Ai b, es s ∈ AddSubmonoid.closure {z | ∃ N ∈ c.lattice,
        F.valuePow (N - 0) ∈ normLtOneInSubalgebra (c.stageRing 0) ∧ ∃ r ∈ c.stageRing A.tower.numBlocks, z = F.valuePow N * r} := by
      refine add_mem (AddSubmonoid.subset_closure ?_) (sum_mem fun s hsS => AddSubmonoid.subset_closure ?_)
      · obtain ⟨r, hr, rfl⟩ := h0
        refine ⟨_, h0L, ?_, r, hr, rfl⟩
        have h := (hEp.2.2.1 ⟨b, t⟩ (Nat.zero_le _)).2
        rw [hphi2] at h
        exact h
      · obtain ⟨h1, h2, -⟩ := hs s hsS
        obtain ⟨r, hr, hr'⟩ := h1
        refine ⟨_, h2, ?_, r, hr, hr'⟩
        have hsS' := Finset.mem_filter.mp hsS
        have h := (hEp.2.2.2.1 ⟨b, t⟩ s (Nat.zero_le _) hsS'.2 A.tower.numBlocks le_rfl).2
        rw [hphi2, ← hsigJ] at h
        convert h using 2
        ring
    have hGm : (blockDataOfChart Ai R0 c Dp (κc c) b).leadingTerm F.valuePow t = 0 ∨
        ∃ γ, c.IsMonomialTimesUnit b.val γ ((blockDataOfChart Ai R0 c Dp (κc c) b).leadingTerm F.valuePow t) := by
      rcases hQ11 ⟨b, t⟩ (Nat.zero_le _) with h | h
      · left; rw [← hGe]; exact h
      · right; rw [← hGe]; exact ⟨_, h⟩
    have hQ12 : (blockDataOfChart Ai R0 c Dp (κc c) b).leadingTerm F.valuePow t ≠ 0 →
        0 < addValReal ((blockDataOfChart Ai R0 c Dp (κc c) b).leadingTerm F.valuePow t) - 0 →
        F.valuePow (addValReal ((blockDataOfChart Ai R0 c Dp (κc c) b).leadingTerm F.valuePow t) - 0) ∈ normLtOneInSubalgebra (c.stageRing 0) := by
      intro hG0 _
      rw [← hGe] at hG0 ⊢
      have h := (hEp.2.2.2.2.1 ⟨b, t⟩ (Nat.zero_le _) hG0).2
      rw [hphi2] at h
      exact h
    have hDu : ((0 : ℝ) : EReal) < addVal (Dp (c.normalizedCoord ⟨b, t⟩)) := (nu_derivation_coord_gt hStd Ai c hc Dp h2phi ⟨b, t⟩).2.2
    have hκR : κc c ⟨b, t⟩ ∈ c.stageRing A.tower.numBlocks :=
      mem_R_of_mem_kap A.maxThick.1 hc hC le_rfl (hκmem c hc c.residueField hQ6a ⟨b, t⟩)
    have h10 := xpow_neg_mul_derivative_mem_normLtOneInSubalgebra_of_decomposition A.maxThick.1 hc hC hO.tower_basic_facts hF (zero_mem _) (Dp (c.normalizedCoord ⟨b, t⟩))
      ((blockDataOfChart Ai R0 c Dp (κc c) b).leadingTerm F.valuePow t) ((blockDataOfChart Ai R0 c Dp (κc c) b).coupling F.valuePow t) (κc c ⟨b, t⟩)
      (e0 + ∑ s ∈ indicesBelow Ai b, es s) ⟨b, t⟩ (fun s => A.coeff i ⟨b, t⟩ s)
      (fun s => ⟨b, s⟩) b.isLt.le hst hDu hC10 (fun s => hcK _ _) hκR (Or.inr rfl) hEcl hGm hQ12
    have h := h10.2.2.2
    rw [neg_zero, frame_xpow_zero hF, one_mul] at h
    exact h

  have hThick : A.tower.IsThick F := A.maxThick.2.1
  have hsplit : ∀ h : A.topField, ((Dsh h : A.topField) : Ω) = ((restrictDerivation A.topField Dlow h : A.topField) : Ω) + Dp h := by
    intro h
    rw [restrictDerivation_apply hDlowtop h, ← hext h, hDlowE, Derivation.sub_apply]
    ring
  have hq : ∀ (θ : Derivation k Ω Ω) (s : ℝ), ((s : ℝ) : EReal) ≤ derivationOrder θ → ∀ z : Ω, z ≠ 0 →
      ‖θ z / z‖ ≤ Real.exp (-s) := by
    intro θ s hs z hz
    have h := le_nu_apply_of_le_phi hs z
    rw [nu_eq_addValReal hz, ← EReal.coe_add] at h
    have h1 := coe_le_nu_iff_norm_le.mp h
    have hzn : ‖z‖ = Real.exp (-addValReal z) := by
      simp only [addValReal, neg_neg]; rw [Real.exp_log (norm_pos_iff.mpr hz)]
    rw [norm_div, hzn, div_le_iff₀ (Real.exp_pos _), ← Real.exp_add]
    refine le_trans h1 (le_of_eq ?_)
    congr 1; ring
  have hq' : ∀ (θ : Derivation k Ω Ω) (s : ℝ), ((s : ℝ) : EReal) ≤ derivationOrder θ → ∀ z : Ω, ‖z‖ ≤ 1 →
      ‖θ z‖ ≤ Real.exp (-s) := by
    intro θ s hs z hz1
    by_cases hz : z = 0
    · rw [hz, _root_.map_zero, norm_zero]; exact (Real.exp_pos _).le
    · have h := hq θ s hs z hz
      rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hz)] at h
      calc ‖θ z‖ ≤ Real.exp (-s) * ‖z‖ := h
        _ ≤ Real.exp (-s) * 1 := mul_le_mul_of_nonneg_left hz1 (Real.exp_pos _).le
        _ = Real.exp (-s) := mul_one _
  have hphiE' : ((A.τ : ℝ) : EReal) ≤ derivationOrder (F.valuePow (gam i) • D0 i - E) :=
    le_trans (EReal.coe_le_coe_iff.mpr (by linarith)) hphiE
  have nsub : ∀ a b : Ω, ‖a - b‖ ≤ Max.max ‖a‖ ‖b‖ := fun a b => by
    simpa [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max a (-b)
  have hxq : ∀ l, ‖E (F.valueCoord l) / F.valueCoord l - abar i l‖ ≤ Real.exp (-A.τ) := by
    intro l
    have h1 : ‖F.valuePow (gam i) * D0 i (F.valueCoord l) / F.valueCoord l - abar i l‖ ≤ Real.exp (-A.τ) :=
      coe_le_nu_iff_norm_le.mp (A.tau_le_nu_coord_x i l)
    have h2 := hq _ _ hphiE' (F.valueCoord l) (hF.valueCoord_ne_zero l)
    have e : E (F.valueCoord l) / F.valueCoord l - abar i l = (F.valuePow (gam i) * D0 i (F.valueCoord l) / F.valueCoord l - abar i l) -
        (F.valuePow (gam i) • D0 i - E) (F.valueCoord l) / F.valueCoord l := by
      simp only [Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]; ring
    rw [e]
    exact le_trans (nsub _ _) (_root_.max_le h1 h2)
  have htq : ∀ q, ‖E (F.residueCoord q) - bbar i q‖ ≤ Real.exp (-A.τ) := by
    intro q
    have h1 : ‖F.valuePow (gam i) * D0 i (F.residueCoord q) - bbar i q‖ ≤ Real.exp (-A.τ) := coe_le_nu_iff_norm_le.mp (A.tau_le_nu_coord_t i q)
    have h2 := hq' _ _ hphiE' (F.residueCoord q) (hF.norm_residueCoord_le_one q)
    have e : E (F.residueCoord q) - bbar i q = (F.valuePow (gam i) * D0 i (F.residueCoord q) - bbar i q) -
        (F.valuePow (gam i) • D0 i - E) (F.residueCoord q) := by
      simp only [Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]; ring
    rw [e]
    exact le_trans (nsub _ _) (_root_.max_le h1 h2)
  have hQ5ok : ∀ e, ChartRequirement.IsAllowed F (A.tower.stageField F A.tower.numBlocks) (ChartRequirement.memMonomialMul I.lowPartExponent (I.lowPartCoeff e)) := by
    intro e
    have hb := le_nu_coeff_lowPartNoTie_of_close hStd hC hO A.maxThick R0 hR0 (abar i) (bbar i) E A.τ hxq htq e
    refine ⟨hNΓ, mul_mem (A.tower.L_mono F (Nat.zero_le _) (xpow_mem_frameFieldAlgClosure hF (neg_mem hNΓ))) (SetLike.coe_mem _), ?_⟩
    show ‖F.valuePow (-N) * _‖ ≤ 1
    rw [norm_mul, Curves.Local.ThickTowers.norm_xpow hF (neg_mem hNΓ), neg_neg]
    have h1 := coe_le_nu_iff_norm_le.mp hb
    calc Real.exp N * ‖_‖ ≤ Real.exp N * Real.exp (-A.τ) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ ≤ 1 := by
          rw [← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by linarith)
  have hQ5 : ∀ e, F.valuePow (-N) * ((basisCoeff A.maxThick.1 hR0 hC hO.tower_basic_facts (restrictDerivation A.topField Dlow) e : A.topField) : Ω)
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
  exact ⟨hlat, hkap, hu0, chartNormalForm_of_splitting hF hC hO.tower_basic_facts A.maxThick.1 hThick hc gam abar bbar i
    (latticeMemRule_meets hmg) Dp h2top h2x h2t hQ6a hQ6b hu R0 hR0 hu0 hlat hkap Dsh (restrictDerivation A.topField Dlow) hsplit
    hNc hQ5 hmE⟩

end Foliation.AllRanks.Local.TerminalTower
