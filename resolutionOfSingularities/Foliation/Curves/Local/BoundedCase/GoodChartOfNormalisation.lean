import Foliation.Curves.Local.BoundedCase.GoodChartExistence
import Foliation.Curves.Local.Derivations.RelativeAlgebraicClosure

universe u

namespace Foliation.Curves.Local.BoundedCase

open Derivations ThickTowers

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem exists_chart_meeting_rules_snoc (hD1 : ValueGroupAndRankBounds K F) (hL8 : ExistsChartWithRequirements K F) : ChartMeetingRulesExistsOnDenseBlock K F := by
  intro hstd T n z hn hTw Q hQ
  obtain ⟨-, -, -, -, -, hTw', -⟩ := hTw
  obtain ⟨c, hc, -, hmeet⟩ := hL8 (T.snoc z) hTw' Q.required Q.latticeExponents Q.maxIdealExponents Q.residueConstants
    (fun b _ => {db | IsBlockData K ((T.snoc z).stageField F b) ((T.snoc z).generator b) db})
    hQ.1 hQ.2.1 hQ.2.2.1 hQ.2.2.2.1 hQ.2.2.2.2 (fun _ => fun _ _ _ => rfl) (fun _ _ _ hdb => hdb)
    (fun _ _ g0 rho0 hg0 => exists_fine_blockData hstd.2 hD1.2.2.1 _ _ g0 rho0 hg0)
  exact ⟨c, hc, hmeet⟩

section Normalise
variable {D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)}

theorem derivationToFun_mem_K (hD : RestrictsToNonzeroDerivation K D) {a : Ω} (ha : a ∈ K) : derivationToFun D a ∈ K := by
  classical
  have haK : a ∈ algClosureInCompletion K := intermediateField_le_ka K ha
  simp only [derivationToFun, dif_pos haK]
  exact hD.apply_mem ⟨a, haK⟩ ha

theorem frameCoeffs_mem (hF : F.IsMonomialFrame) (hD : RestrictsToNonzeroDerivation K D) (e : Fin F.valueRank ⊕ Fin F.residueTrdeg) :
    frameCoeffs F D e ∈ K := by
  rcases e with i | j
  · exact div_mem (derivationToFun_mem_K hD (hF.valueCoord_mem i)) (hF.valueCoord_mem i)
  · exact derivationToFun_mem_K hD (hF.residueCoord_mem j)

theorem norm_frameCoeffs_le_maxFrameCoeff (h : Nonempty (Fin F.valueRank ⊕ Fin F.residueTrdeg)) :
    ∀ e, ‖frameCoeffs F D e‖ ≤ ‖frameCoeffs F D (maxFrameCoeffIndex F D h)‖ :=
  (Finite.exists_max (fun e => ‖frameCoeffs F D e‖)).choose_spec

theorem maxFrameCoeff_eq_of_exists_ne_zero (h : ∃ e, frameCoeffs F D e ≠ 0) :
    maxFrameCoeff F D = frameCoeffs F D (maxFrameCoeffIndex F D ⟨h.choose⟩) := by
  classical
  simp only [maxFrameCoeff, dif_pos h]

theorem maxFrameCoeff_eq_one_of_killsBaseField (h : KillsBaseField F D) : maxFrameCoeff F D = 1 := by
  classical
  have : ¬ ∃ e, frameCoeffs F D e ≠ 0 := fun ⟨e, he⟩ => he (h e)
  simp only [maxFrameCoeff, dif_neg this]

theorem maxFrameCoeff_mem (hF : F.IsMonomialFrame) (hD : RestrictsToNonzeroDerivation K D) : maxFrameCoeff F D ∈ K := by
  by_cases h : ∃ e, frameCoeffs F D e ≠ 0
  · rw [maxFrameCoeff_eq_of_exists_ne_zero h]; exact frameCoeffs_mem hF hD _
  · have hk : KillsBaseField F D := fun e => by by_contra he; exact h ⟨e, he⟩
    rw [maxFrameCoeff_eq_one_of_killsBaseField hk]; exact one_mem K

theorem maxFrameCoeff_ne_zero : maxFrameCoeff F D ≠ 0 := by
  by_cases h : ∃ e, frameCoeffs F D e ≠ 0
  · rw [maxFrameCoeff_eq_of_exists_ne_zero h]
    intro h0
    have hs := norm_frameCoeffs_le_maxFrameCoeff (D := D) ⟨h.choose⟩ h.choose
    rw [h0, norm_zero] at hs
    exact h.choose_spec (norm_le_zero_iff.mp hs)
  · have hk : KillsBaseField F D := fun e => by by_contra he; exact h ⟨e, he⟩
    rw [maxFrameCoeff_eq_one_of_killsBaseField hk]; exact one_ne_zero

theorem to_ka_coe {a : Ω} (ha : a ∈ algClosureInCompletion K) : ((toAlgClosureInCompletion K a : algClosureInCompletion K) : Ω) = a := by
  classical
  simp only [toAlgClosureInCompletion, dif_pos ha]

theorem derivationToFun_normalise (hF : F.IsMonomialFrame) (hD : RestrictsToNonzeroDerivation K D) (h : Ω) :
    derivationToFun (normalise F D) h = derivationToFun D h / maxFrameCoeff F D := by
  classical
  have ha : maxFrameCoeff F D ∈ algClosureInCompletion K := intermediateField_le_ka K (maxFrameCoeff_mem hF hD)
  by_cases hh : h ∈ algClosureInCompletion K
  · simp only [derivationToFun, dif_pos hh, normalise, Derivation.smul_apply, smul_eq_mul,
      IntermediateField.coe_mul, IntermediateField.coe_inv, to_ka_coe ha]
    rw [div_eq_inv_mul]
  · simp only [derivationToFun, dif_neg hh, zero_div]

theorem frameCoeffs_normalise (hF : F.IsMonomialFrame) (hD : RestrictsToNonzeroDerivation K D) (e : Fin F.valueRank ⊕ Fin F.residueTrdeg) :
    frameCoeffs F (normalise F D) e = frameCoeffs F D e / maxFrameCoeff F D := by
  rcases e with i | j
  · simp only [frameCoeffs, derivationToFun_normalise hF hD]; ring
  · simp only [frameCoeffs, derivationToFun_normalise hF hD]

theorem restrictsToNonzeroDerivation_normalise (hF : F.IsMonomialFrame) (hD : RestrictsToNonzeroDerivation K D) : RestrictsToNonzeroDerivation K (normalise F D) := by
  have hK := maxFrameCoeff_mem hF hD
  have hne := maxFrameCoeff_ne_zero (F := F) (D := D)
  refine ⟨fun a ha => ?_, ?_⟩
  · have e := derivationToFun_normalise hF hD (a : Ω)
    classical
    simp only [derivationToFun, dif_pos a.2] at e
    rw [show (⟨(a : Ω), a.2⟩ : algClosureInCompletion K) = a from rfl] at e
    rw [e]
    exact div_mem (hD.apply_mem a ha) hK
  · obtain ⟨a, ha, hDa⟩ := hD.exists_apply_ne_zero
    refine ⟨a, ha, fun h0 => hDa ?_⟩
    have e := derivationToFun_normalise hF hD (a : Ω)
    classical
    simp only [derivationToFun, dif_pos a.2] at e
    rw [show (⟨(a : Ω), a.2⟩ : algClosureInCompletion K) = a from rfl, h0] at e
    have : ((D a : algClosureInCompletion K) : Ω) = 0 := by
      rcases div_eq_zero_iff.mp e.symm with h | h
      · exact h
      · exact absurd h hne
    exact Subtype.ext this

theorem isNormalised_normalise (hF : F.IsMonomialFrame) (hD : RestrictsToNonzeroDerivation K D) :
    IsNormalised F (normalise F D) := by
  by_cases h : ∃ e, frameCoeffs F D e ≠ 0
  · right
    have hspec := norm_frameCoeffs_le_maxFrameCoeff (D := D) ⟨h.choose⟩
    have hne := maxFrameCoeff_ne_zero (F := F) (D := D)
    have hpos : 0 < ‖maxFrameCoeff F D‖ := norm_pos_iff.mpr hne
    refine ⟨fun e => ?_, maxFrameCoeffIndex F D ⟨h.choose⟩, ?_⟩
    · rw [frameCoeffs_normalise hF hD, norm_div, div_le_one hpos, maxFrameCoeff_eq_of_exists_ne_zero h]
      exact hspec e
    · rw [frameCoeffs_normalise hF hD, ← maxFrameCoeff_eq_of_exists_ne_zero h, div_self hne, norm_one]
  · left
    intro e
    have hk : frameCoeffs F D e = 0 := by by_contra he; exact h ⟨e, he⟩
    rw [frameCoeffs_normalise hF hD, hk, zero_div]

end Normalise

open Classical in

noncomputable def monomialUnitRule (T' : BlockTower Ω) (h : Ω) : RequirementRules T' :=
  ⟨fun j _ => if j = T'.numBlocks then {F.valuePow (-addValReal h) * h, F.valuePow (addValReal h) * h⁻¹} else ∅,
    fun _ _ => {addValReal h}, fun _ _ => if addValReal h = 0 then ∅ else {|addValReal h|}, fun _ _ => ∅⟩

theorem monomialUnitRule_isAdmissible (hF : F.IsMonomialFrame) {T' : BlockTower Ω} (htop : T'.stageField F T'.numBlocks = algClosureInCompletion K) {h : Ω}
    (hh : h ∈ algClosureInCompletion K) (h0 : h ≠ 0) (hγ : addValReal h ∈ divisibleValueGroup K) : (monomialUnitRule (F := F) T' h).IsAdmissible F := by
  refine ⟨fun j => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩,
    ?_, ?_, ?_, ?_⟩
  · intro j d x hx
    by_cases hj : j = T'.numBlocks
    · subst hj
      rw [htop]
      simp only [monomialUnitRule, if_true, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · refine ⟨mul_mem (hF.valuePow_mem _ (neg_mem hγ)) hh, ?_⟩
        rw [norm_mul, ThickTowers.norm_xpow hF (neg_mem hγ), ThickTowers.norm_eq_exp_addValReal h0, ← Real.exp_add]; simp
      · refine ⟨mul_mem (hF.valuePow_mem _ hγ) (inv_mem hh), ?_⟩
        rw [norm_mul, ThickTowers.norm_xpow hF hγ, norm_inv, ThickTowers.norm_eq_exp_addValReal h0, ← Real.exp_neg,
          ← Real.exp_add]; simp
    · simp [monomialUnitRule, hj] at hx
  · intro j d e he
    simp only [monomialUnitRule, Finset.mem_singleton] at he
    subst he; exact hγ
  · intro j d e he
    by_cases h0' : addValReal h = 0
    · simp [monomialUnitRule, h0'] at he
    · simp only [monomialUnitRule, h0', if_false, Finset.mem_singleton] at he
      subst he
      refine ⟨?_, abs_pos.mpr h0'⟩
      rcases abs_choice (addValReal h) with h1 | h1 <;> rw [h1]
      · exact hγ
      · exact neg_mem hγ
  · intro j d x hx; simp [monomialUnitRule] at hx

theorem monomialUnitRule_meets (hF : F.IsMonomialFrame) {T' : BlockTower Ω} {h : Ω} (h0 : h ≠ 0) {c : TowerChart F T'}
    (hm : (monomialUnitRule (F := F) T' h).Meets c) : c.IsMonomialTimesUnit T'.numBlocks (addValReal h) h := by
  refine ⟨h0, (hm 0 (Nat.zero_le _)).2.1 _ (by simp [monomialUnitRule]), ?_, ?_, ?_⟩
  · exact (hm T'.numBlocks le_rfl).1 (show F.valuePow (-addValReal h) * h ∈ (((monomialUnitRule (F := F) T' h).required T'.numBlocks c.dataPairs :
      Finset Ω) : Set Ω) by simp [monomialUnitRule])
  · exact (hm T'.numBlocks le_rfl).1 (show F.valuePow (addValReal h) * h⁻¹ ∈ (((monomialUnitRule (F := F) T' h).required T'.numBlocks c.dataPairs :
      Finset Ω) : Set Ω) by simp [monomialUnitRule])
  · by_cases h0' : addValReal h = 0
    · rw [h0', abs_zero, Derivations.xpow_zero hF]; exact one_mem _
    · exact ((hm 0 (Nat.zero_le _)).2.2.1 |addValReal h| (by simp [monomialUnitRule, h0'])).1

theorem scaledGoodChartExists_of_goodChartExists (hstd : IsStandardFramedSetup K F) (hD1 : ValueGroupAndRankBounds K F) {D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)}
    (hD : RestrictsToNonzeroDerivation K D) (hT1 : GoodChartExists K F (normalise F D)) : ScaledGoodChartExists K F D := by
  classical
  obtain ⟨T, n, z, T', hTw, hall⟩ := hT1
  refine ⟨T, n, z, T', hTw, fun Q hQ hg => ?_⟩
  have hF := hstd.2
  have haK : maxFrameCoeff F D ∈ algClosureInCompletion K := intermediateField_le_ka K (maxFrameCoeff_mem hF hD)
  have ha0 : maxFrameCoeff F D ≠ 0 := maxFrameCoeff_ne_zero
  have hγa : addValReal (maxFrameCoeff F D) ∈ divisibleValueGroup K := hD1.1 _ ha0
  let Q' : ℝ → RequirementRules T' := fun γ => (Q γ).union (monomialUnitRule (F := F) T' (maxFrameCoeff F D))
  have hQ' : ∀ γ, (Q' γ).IsAdmissible F := fun γ => RequirementRules.union_isAdmissible (hQ γ)
    (monomialUnitRule_isAdmissible hF hTw.2.2.2.2.2.2 haK ha0 hγa)
  have hg' : GammaOnlyAtLevelZero Q' := by
    intro γ γ' j hj
    have hq := hg γ γ' j hj
    simp only [Q', RequirementRules.union, hq.1, hq.2.1, hq.2.2.1, hq.2.2.2, true_and]
  obtain ⟨c, hc, γ, hγ, hγL, hmeet, θ, hθ, hgood⟩ := hall Q' hQ' hg'
  refine ⟨c, hc, γ, hγ, hγL, RequirementRules.meets_union_left hmeet,
    monomialUnitRule_meets hF ha0 (RequirementRules.meets_union_right hmeet), θ, fun h => ?_, hgood⟩
  rw [hθ h, derivationToFun_normalise hF hD, mul_div_assoc]

theorem scaledGoodChartExists_of_inputs (hstd : IsStandardFramedSetup K F) (D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)) (hD : RestrictsToNonzeroDerivation K D)
    (hD1 : ValueGroupAndRankBounds K F) (hB : TowerFieldsBasicFacts K F) (h4 : FiniteSetInBlockRingOfFine K F) (h5 : BlockRingHenselisationOverHenselianBase K F) (h7 : ChartRingsRegularHenselisation K F)
    (h14 : ChartDerivationsMonomialAndBounded K F) (h15 : MaxThickTowerDerivationStructure K F)
    (hL2 : PhiBaseFieldEqInfFrameCoeffs K F) (hD8 : AdaptedTowerExists K F) (hT : ExistsGoodChartOfAdaptedTower K F)
    (hD2 : IntegralTranscendenceBasisExists K F) (hD3 : MaxThickChartExists K F) (hD5 : CoeffValuationBoundExists K F) (hL1z : TopFieldEqOfNoDenseBlock K F) (hL7 : ContinuousExtensionOfBounded K F)
    (hL1 : ∀ S : NormalModule.DenseBlockData F, S.IsStandard → 0 < S.trdeg → S.IsInfiniteBreadthBlock)
    (hP1 : ∀ S : NormalModule.DenseBlockData F, S.IsStandard → ∀ C, S.UnboundedCaseGoodChartExists C)
    (hDC : DenseCaseExists K F (normalise F D)) :
    ScaledGoodChartExists K F D :=
  scaledGoodChartExists_of_goodChartExists hstd hD1 hD
    (goodChartExists_of_normalised hstd (normalise F D) (restrictsToNonzeroDerivation_normalise hstd.2 hD) (isNormalised_normalise hstd.2 hD)
      hD1 hB h4 h5 h7 h14 h15 hL2 hD8 hT hD2 hD3 hD5 hL1z hL7 hL1 hP1 hDC)

end Foliation.Curves.Local.BoundedCase
