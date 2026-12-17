import Foliation.Curves.Local.BoundedCase.SharedCaseFacts
import Foliation.Curves.Local.BoundedCase.HypothesesNonvacuous

universe u

namespace Foliation.Curves.Local.BoundedCase

open Derivations BoundedCase
open ThickTowers
open NormalModule

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem dhat_eq_continuousExtension_of_bounded (I : DenseCaseInputs K F) (S : DenseBlockData F) (hS : S.IsStandard) (hD : RestrictsToNonzeroDerivation K S.derivation) (hB : IsBoundedDerivation S.derivation) :
    S.extendedDerivation = continuousExtension S.derivation := by
  classical
  have hT : S.tower.IsBlockTower F := hS.tower_maxThick.1
  have hLK : S.tower.stageField F S.tower.numBlocks ≤ algClosureInCompletion K := (I.c1Basic.2.2.2.1 S.tower hT S.tower.numBlocks S.tower.numBlocks le_rfl).2
  obtain ⟨hDD, hagree, -⟩ := I.continuousExtensionOfBounded I.standing S.derivation hD hB
  have hex : ∃ θ : Derivation k Ω Ω, θ ∈ Derivations.boundedDerivations k Ω ∧ ∀ a : S.towerTopField, θ a = S.derivationFn a := by
    refine ⟨continuousExtension S.derivation, hDD, fun a => ?_⟩
    rw [hagree ⟨a, hLK a.2⟩]
    show _ = derivationToFun S.derivation (a : Ω)
    rw [derivationToFun_apply_of_mem S.derivation (hLK a.2)]
  have huniq := (I.c1L15.2.2.1 S.tower hS.tower_maxThick).1 (restrictDerivation hLK S.derivation)
  have h1 : S.extendedDerivation ∈ Derivations.boundedDerivations k Ω ∧ ∀ a : S.tower.stageField F S.tower.numBlocks, S.extendedDerivation a = restrictDerivation hLK S.derivation a := by
    unfold DenseBlockData.extendedDerivation
    rw [dif_pos hex]
    refine ⟨hex.choose_spec.1, fun a => ?_⟩
    rw [hex.choose_spec.2 a, restrictDerivation_apply]; rfl
  have h2 : continuousExtension S.derivation ∈ Derivations.boundedDerivations k Ω ∧ ∀ a : S.tower.stageField F S.tower.numBlocks, continuousExtension S.derivation a = restrictDerivation hLK S.derivation a := by
    refine ⟨hDD, fun a => ?_⟩
    rw [restrictDerivation_apply, hagree ⟨a, hLK a.2⟩, derivationToFun_apply_of_mem S.derivation (hLK a.2)]
  exact huniq.unique h1 h2

theorem dense_divisibleValueGroup (hF : F.IsMonomialFrame) (hr : 0 < F.valueRank) :
    Dense (((divisibleValueGroup K).toAddSubgroup : AddSubgroup ℝ) : Set ℝ) := by
  rw [dense_iff_exists_between]
  intro a b hab
  obtain ⟨ρ, hρ, h1, h2⟩ := exists_divisibleValueGroup_btwn hF hr hab
  exact ⟨ρ, hρ, h1, h2⟩

variable (K F) in

structure LocalConstructionInputs : Prop where
  holds_MaxThickChartExists : MaxThickChartExists K F
  holds_IsInfiniteBreadthBlock : ∀ S : DenseBlockData F, S.IsStandard → 0 < S.trdeg → S.IsInfiniteBreadthBlock
  holds_CyclicVectorCompanionData : ∀ S : DenseBlockData F, S.CyclicVectorCompanionData
  holds_NablaDzEqMatrix : ∀ S : DenseBlockData F, S.NablaDzEqMatrix
  holds_ExistsBasisNearCompanion : ∀ S : DenseBlockData F, S.ExistsBasisNearCompanion
  holds_BlockAndBoundAfterBasisChange : ∀ S : DenseBlockData F, S.BlockAndBoundAfterBasisChange
  holds_AdmissibleChartsExist : ∀ S : DenseBlockData F, S.IsStandard → 0 < S.trdeg → ∀ C Ca : ℝ, S.AdmissibleChartsExist C Ca

variable (K F) in

def DenseCaseOfPhiEqBound : Prop :=
  ∀ (D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)) (I : DenseCaseInputs K F) (U : BoundedCaseChoices K F D), U.IsGoodSetup →
    ((U.adaptedTower.φ : ℝ) : EReal) = phiBaseField F D → ((U.adaptedTower.φ : ℝ) : EReal) ≤ newtonSlopeOfCoeffs U.α → U.patternStep = 0 →
    Nonempty (DenseCase K F D U.adaptedTower.tower U.denseBlock)

variable (K F) in

def DenseCaseOfSLtPhi : Prop :=
  ∀ (D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)) (I : DenseCaseInputs K F) (U : BoundedCaseChoices K F D), U.IsGoodSetup →
    newtonSlopeOfCoeffs U.α < ((U.adaptedTower.φ : ℝ) : EReal) → (U.patternStep : EReal) = newtonSlopeOfCoeffs U.α →
    Nonempty (DenseCase K F D U.adaptedTower.tower U.denseBlock)

variable (K F) in

def DenseCaseOfSEqPhi : Prop :=
  ∀ (D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)) (I : DenseCaseInputs K F) (U : BoundedCaseChoices K F D), U.IsGoodSetup →
    newtonSlopeOfCoeffs U.α = ((U.adaptedTower.φ : ℝ) : EReal) → ((U.adaptedTower.φ : ℝ) : EReal) < phiBaseField F D → U.patternStep = U.adaptedTower.φ →
    Nonempty (DenseCase K F D U.adaptedTower.tower U.denseBlock)

variable (K F) in

def DenseCaseOfPhiLtS : Prop :=
  ∀ (D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)) (I : DenseCaseInputs K F) (U : BoundedCaseChoices K F D), U.IsGoodSetup →
    ((U.adaptedTower.φ : ℝ) : EReal) < newtonSlopeOfCoeffs U.α → ((U.adaptedTower.φ : ℝ) : EReal) < phiBaseField F D → U.adaptedTower.φ < U.patternStep →
    (U.patternStep : EReal) ≤ phiBaseField F D → Nonempty (DenseCase K F D U.adaptedTower.tower U.denseBlock)

theorem denseCaseExists_of_four_cases (I : DenseCaseInputs K F) (J : LocalConstructionInputs K F) (ha : DenseCaseOfPhiEqBound K F)
    (hb : DenseCaseOfSLtPhi K F) (hg : DenseCaseOfSEqPhi K F) (hd : DenseCaseOfPhiLtS K F)
    (D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)) : DenseCaseExists K F D := by
  intro hstd hD hN hbd A hA n z hn hzK hzO hzi hzs
  classical
  have hF := hstd.2
  have hr : 0 < F.valueRank := I.c1D1.2.2.1
  obtain ⟨hDD, hagree, hKhat⟩ := I.continuousExtensionOfBounded hstd D hD hbd
  obtain ⟨Rf, hRf⟩ := J.holds_MaxThickChartExists hstd A.tower A.isMaxThick
  let S0 : DenseBlockData F := ⟨D, A.tower, n, z, Rf⟩
  have hS0 : S0.IsStandard := ⟨hstd, hD.apply_mem, hD.exists_apply_ne_zero, A.isMaxThick, A.elem_mem, hzK, hzi, hzs, hRf⟩
  have hDB : S0.IsDerivationBounded := hbd
  have hDhat : S0.extendedDerivation = continuousExtension D := dhat_eq_continuousExtension_of_bounded I S0 hS0 hD hbd
  have hext : ExtendsDerivation S0.derivation S0.extendedDerivation := by
    intro h
    show S0.extendedDerivation (h : Ω) = ((D h : algClosureInCompletion K) : Ω)
    rw [hDhat]; exact hagree h
  obtain ⟨-, -, -, -, ω, Tm, α, hT1, hT2, -, hT4, -, hT5, -, hsval⟩ := J.holds_CyclicVectorCompanionData S0 hS0 hDB hext

  have hφL0 : ((A.φ : ℝ) : EReal) ≤ phiBaseField F D := by
    have hne := continuousExtension_ne_zero hD hagree
    have h2 := I.phiBaseFieldEqInfFrameCoeffs hstd (continuousExtension D) hDD hne hKhat
    rw [frameCoeffsOfDerivation_continuousExtension_eq_frameCoeffs hF hagree] at h2
    have hle : derivationOrder (continuousExtension D) ≤ derivationOrderOn (frameFieldAlgClosure F) (fun h => continuousExtension D h) := by
      unfold derivationOrder derivationOrderOn
      exact le_iInf₂ fun h hh => iInf₂_le (h : Ω) (fun e => hh (Subtype.ext e))
    rw [← A.hφ]
    unfold phiBaseField
    rw [← h2]
    exact hle

  have key : ∀ s0 : ℝ, s0 ∈ divisibleValueGroup K → (s0 : EReal) ≤ newtonSlopeOfCoeffs α →
      ∃ (znew : Fin n → Ω) (C Cev : ℝ) (Sflat : Finset Ω) (ρ7 : ℝ),
        (⟨A, n, znew, Rf, C, Cev, s0, α, Sflat, ρ7⟩ : BoundedCaseChoices K F D).IsGoodSetup := by
    intro s0 hs0 hs0s
    obtain ⟨znew, hSnew, -, -, -, hB⟩ :=
      J.holds_ExistsBasisNearCompanion S0 hS0 hDB hzO hext ω Tm α hT1 hT2 hT4 hT5 (gapBound n s0)
    let S' : DenseBlockData F := S0.withDenseBlock znew
    have hL1' : S'.IsInfiniteBreadthBlock := J.holds_IsInfiniteBreadthBlock S' hSnew hn
    have hB' := hB S'.connectionEntry (J.holds_NablaDzEqMatrix S' hSnew hDB hext)
    obtain ⟨-, hC⟩ := J.holds_BlockAndBoundAfterBasisChange S' hSnew hn
    obtain ⟨C, hCb, -, hCz⟩ := hC 0 (zero_mem _)
    obtain ⟨Cev, hCev, hCevgt⟩ := exists_mem_divisibleValueGroup_gt hstd.1.2.2 (2 * C + Rf.totalGap.toReal)
    obtain ⟨ρ0, -, hρ0⟩ := J.holds_AdmissibleChartsExist S' hSnew hn C C hCb (Or.inr rfl) hCz ∅ (by simp)
    obtain ⟨Sf, hSf⟩ := hRf.isBaseChart.residueField_fg
    refine ⟨znew, C, Cev, Sf, ρ0, hA, hD, hN, hbd, hSnew, hn, hCb, hCz, hCev, hCevgt.le, hs0, hs0s, hB',
      hSf, ?_, ?_, hL1'⟩
    · intro zd hzd hlt
      obtain ⟨c, hc, -⟩ := (hρ0 zd hzd hlt).2.2 (toLowerLevelRequirements S' (RequirementRules.empty S'.tower))
        (toLowerLevelRequirements_valid hF hr S' (isAdmissible_empty (F := F) S'.tower))
      exact ⟨c, hc⟩
    · exact ⟨A.isMaxThick, A.elem_mem, hSnew.denseBlock_mem_field, fun h => absurd h hn.ne', fun _ => rfl,
        (A.tower.isTower_snoc_iff znew F).2 ⟨A.isMaxThick.1, hL1'.1⟩, hL1'.2.2⟩

  rcases (exactly_one_case A.φ (phiBaseField F D) (newtonSlopeOfCoeffs α) hφL0).1 with hβ | hα' | hγ | hδ
  ·
    obtain ⟨s, hsg, hseq⟩ : ∃ s ∈ divisibleValueGroup K, newtonSlopeOfCoeffs α = (s : EReal) := by
      rcases hsval with h | h
      · exfalso; unfold ExponentLtPhi at hβ; rw [h] at hβ; exact not_top_lt hβ
      · exact h
    obtain ⟨znew, C, Cev, Sf, ρ7, hOk⟩ := key s hsg (le_of_eq hseq.symm)
    exact ⟨n, znew, hn, hOk.isC4Tower, hb D I _ hOk hβ hseq.symm⟩
  ·
    obtain ⟨h1, h2⟩ := hα'
    have hφ0 : A.φ = 0 := by
      rcases phiL0_eq_zero_or_top_of_isNormalised hN with h | h
      · rw [h] at h2; exact_mod_cast h2
      · rw [h] at h2; exact absurd h2 (EReal.coe_ne_top _)
    have h0s : ((0 : ℝ) : EReal) ≤ newtonSlopeOfCoeffs α := by rw [← hφ0]; exact h1
    obtain ⟨znew, C, Cev, Sf, ρ7, hOk⟩ := key 0 (zero_mem _) h0s
    exact ⟨n, znew, hn, hOk.isC4Tower, ha D I _ hOk h2 h1 rfl⟩
  ·
    obtain ⟨h1, h2⟩ := hγ
    have hφg : A.φ ∈ divisibleValueGroup K := by
      rcases hsval with h | ⟨s, hsg, hs⟩
      · rw [h] at h1; exact absurd h1.symm (EReal.coe_ne_top _)
      · rw [hs] at h1
        have : s = A.φ := by exact_mod_cast h1
        rw [← this]; exact hsg
    obtain ⟨znew, C, Cev, Sf, ρ7, hOk⟩ := key A.φ hφg (le_of_eq h1.symm)
    exact ⟨n, znew, hn, hOk.isC4Tower, hg D I _ hOk h1 h2 rfl⟩
  ·
    obtain ⟨h1, h2⟩ := hδ
    obtain ⟨s0, hs0g, hs0gt, hs0le⟩ := exists_mem_dense_Ioc_ereal (divisibleValueGroup K).toAddSubgroup (dense_divisibleValueGroup hF hr) A.φ
      (min (newtonSlopeOfCoeffs α) (phiBaseField F D)) (lt_min h1 h2)
    obtain ⟨znew, C, Cev, Sf, ρ7, hOk⟩ := key s0 hs0g (le_trans hs0le (min_le_left _ _))
    exact ⟨n, znew, hn, hOk.isC4Tower, hd D I _ hOk h1 h2 hs0gt (le_trans hs0le (min_le_right _ _))⟩

end Foliation.Curves.Local.BoundedCase
