import Foliation.AllRanks.Local.TerminalCase.ChartRowTools

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open IsLocalRing Curves.Local.Derivations Curves.LocalToGlobal StrictHenselianSetting GoodLocus Statement GradedData RuleLists Foliation.Statement TowerCharts
open TerminalCase
open Curves.Local.NormalModule

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {S : StrictHenselianSetting k Ω E} {Ξ : Type} [AddCommGroup Ξ] [Fintype Ξ] {TS : TerminalSettingData S Ξ}

theorem frameDeriv_eq_principalPart_add_xpow_smul (hTS : TS.IsTerminalSettingData) {CS : TerminalChartData TS} (hCS : CS.IsTerminalChart) (j : Fin TS.ρ) :
    ∃ V0 : Derivation k E E, V0 ∈ S.chartLogDerivations CS.chart (TS.chartExponents CS.completionExponent) ∧
      TS.frameDeriv j = principalPart S (TS.frameDeriv j) (CS.connCoeff j) (TS.chartExponents CS.completionExponent) + S.liftedMonomial CS.errorExponent • V0 ∧
      (∀ a ∈ algClosureInCompletion S.residueField, TS.frame.scaledFrameAnchor S.frame j a ∈ algClosureInCompletion S.residueField ∧
        principalPart S (TS.frameDeriv j) (CS.connCoeff j) (TS.chartExponents CS.completionExponent) (S.residueEvalInv a) = S.residueEvalInv (TS.frame.scaledFrameAnchor S.frame j a)) ∧
      (∀ (i : Fin S.numRoots) (L : Fin S.dim), (L : ℕ) = i →
        principalPart S (TS.frameDeriv j) (CS.connCoeff j) (TS.chartExponents CS.completionExponent) (S.scaledParam (TS.chartExponents CS.completionExponent) L) =
          (S.residueEvalInv (TS.toCoordData.algebroid.boundaryCoeffApply (TS.frame.scaledFrameMatrix S.frame j) i) - S.residueEvalInv (TS.frame.logDerivOfMonomial S.frame j (2 * CS.completionExponent))) *
            S.scaledParam (TS.chartExponents CS.completionExponent) L) ∧
      (∀ L : Fin S.dim, S.numRoots ≤ (L : ℕ) →
        principalPart S (TS.frameDeriv j) (CS.connCoeff j) (TS.chartExponents CS.completionExponent) (S.scaledParam (TS.chartExponents CS.completionExponent) L) =
          (∑ l' : Fin S.dim, if S.numRoots ≤ (l' : ℕ) then
            S.liftedMonomial (TS.chartExponents CS.completionExponent l' - TS.chartExponents CS.completionExponent L) * CS.connCoeff j L l' * S.scaledParam (TS.chartExponents CS.completionExponent) l' else 0) -
          S.residueEvalInv (TS.frame.logDerivOfMonomial S.frame j (TS.chartExponents CS.completionExponent L)) * S.scaledParam (TS.chartExponents CS.completionExponent) L) ∧
      (∀ g ∈ CS.chart.lattice, TS.frame.logDerivOfMonomial S.frame j g ∈ CS.chart.stageRing S.extendedTower.numBlocks) ∧
      (∀ (a b : Fin (S.dim - S.numRoots)) (l l' : Fin S.dim), (l : ℕ) = S.numRoots + a → (l' : ℕ) = S.numRoots + b →
        S.liftedMonomial (TS.chartExponents CS.completionExponent l' - TS.chartExponents CS.completionExponent l) * CS.connCoeff j l l' ∈ CS.finalChart ∧
        S.residueEval (S.liftedMonomial (TS.chartExponents CS.completionExponent l' - TS.chartExponents CS.completionExponent l) * CS.connCoeff j l l') =
          TS.adaptedConnMatrix₂ j a b - if a = b then TS.frame.logDerivOfMonomial S.frame j (TS.adaptedExponent₂ a) else 0) ∧
      0 < CS.errorExponent ∧ CS.errorExponent ∈ divisibleValueGroup S.residueField ∧ S.frame.valuePow CS.errorExponent ∈ CS.chart.stageRing 0 := by
  have hSr := hTS.isStdG.toIsStandardRings
  have hP := hasSettingValuationFacts_of_toIsStandardRings hSr
  have hL1 := hP.b2L1
  have hD5 := hP.b2D5
  have h7 := hP.c1L7
  have hDer : DualDerivationsExist S := CodimOne.CurvesInputs.dualDerivationsExist_of_coefficientFieldLifts S hSr hL1
  have hF : S.frame.IsMonomialFrame := hSr.frame_standard.2
  obtain ⟨hc, -, -, -, -, -, -, hMi, -, -, -, -⟩ := hCS.meetsRules.1
  have hMG : ∀ i, TS.chartExponents CS.completionExponent i ∈ divisibleValueGroup S.residueField := fun i => RuleLists.mem_divisibleValueGroup_of_mem_Lat hc (hMi i).2.1.1
  have hML : ∀ i, TS.chartExponents CS.completionExponent i ∈ CS.chart.lattice := fun i => (hMi i).2.1.1
  have hfp : ∀ p, Statement.derivCoordCoeff S (TS.frameDeriv j) p ∈ S.strictHenselization := fun p => derivCoordCoeff_mem_Osh hTS.isStdG (frameDeriv_inHenselLogDerivations' hTS j) p
  have hDj : ∀ a : algClosureInCompletion S.residueField, ((TS.residueFrameDeriv j a : algClosureInCompletion S.residueField) : Ω) = TS.frame.scaledFrameAnchor S.frame j a :=
    (terminalDerivationOnAlgClosure S Ξ TS hTS j).1
  have hLJ' : S.extendedTower.stageField S.frame S.extendedTower.numBlocks = algClosureInCompletion S.residueField := hSr.extendedTower_spec.2.2.2.2.2.2
  have hEv := linearCoeffResiduesAgree_of_isTerminalChart hTS hCS
  obtain ⟨θ, hθv, hθL, -⟩ : ∃ θ : Derivation k (S.extendedTower.stageField S.frame S.extendedTower.numBlocks) (S.extendedTower.stageField S.frame S.extendedTower.numBlocks),
      (∀ a ∈ algClosureInCompletion S.residueField, derivationToFun θ a = TS.frame.scaledFrameAnchor S.frame j a) ∧ θ ∈ CS.chart.logDerivations ∧
      ∀ (p : S.extendedTower.Index) (s : S.extendedTower.stageField S.frame S.extendedTower.numBlocks), (s : Ω) = CS.chart.normalizedCoord p →
        ((θ s : S.extendedTower.stageField S.frame S.extendedTower.numBlocks) : Ω) ∈ normLtOneInSubalgebra (CS.chart.stageRing S.extendedTower.numBlocks) := by
    have P4 := terminalDerivation_adapted S Ξ TS hTS CS hCS j
    rcases hCS.tower_shape with ⟨-, hT, -⟩ | ⟨-, hT, -⟩
    · obtain ⟨V, hVv, hVL, hVu, -⟩ := P4.2.1 hT
      obtain ⟨θ, hθ, hθL, hθu⟩ := chart_cast_mem_lam hT CS.chart V hVL hVu
      refine ⟨θ, fun a ha => ?_, hθL, hθu⟩
      have haV : a ∈ (TS.denseBlockData j).denseTopField := by
        have h := hLJ'; rw [hT] at h
        show a ∈ ((rescaledTower S.frame TS.tower TS.towerShift).snoc S.denseBlock).stageField S.frame ((rescaledTower S.frame TS.tower TS.towerShift).snoc S.denseBlock).numBlocks
        rw [h]; exact ha
      exact (hθ a).trans ((Curves.Local.BoundedCase.derivationToFun_apply_of_mem V haV).trans (hVv ⟨a, haV⟩))
    · obtain ⟨V, hVv, hVL, hVu⟩ := P4.2.2 hT
      obtain ⟨θ, hθ, hθL, hθu⟩ := chart_cast_mem_lam hT CS.chart V hVL hVu
      refine ⟨θ, fun a ha => ?_, hθL, hθu⟩
      have haV : a ∈ (TS.denseBlockData j).towerTopField := by
        have h := hLJ'; rw [hT] at h
        show a ∈ (rescaledTower S.frame TS.tower TS.towerShift).stageField S.frame (rescaledTower S.frame TS.tower TS.towerShift).numBlocks
        rw [h]; exact ha
      exact (hθ a).trans ((Curves.Local.BoundedCase.derivationToFun_apply_of_mem V haV).trans (hVv ⟨a, haV⟩))
  obtain ⟨-, -, -, -, -, -, -, -, hab, hfev⟩ := frameExpansionOfTerminalDerivation S Ξ TS hTS j
  have hXev : Statement.residueDerivation S (TS.frameDeriv j) = TS.residueFrameDeriv j := by
    refine residueDerivation_eq_of_coord hSr hL1 hDer (TS.residueFrameDeriv j) (fun p => ?_) hfp
    have hcK := ExpansionFormula.residueCoord_mem_algebraicClosure hSr p
    rw [Curves.Local.BoundedCase.derivationToFun_apply_of_mem _ hcK, hDj ⟨_, hcK⟩, hfev p]
    have hx : frameSelfFactor S p ≠ 0 := by
      unfold frameSelfFactor
      split_ifs with hp
      · rcases p with i | q
        · exact hF.valueCoord_ne_zero i
        · simp at hp
      · exact one_ne_zero
    rw [div_mul_cancel₀ _ hx]
  have hθX : ∀ a ∈ algClosureInCompletion S.residueField, derivationToFun θ a = derivationToFun (Statement.residueDerivation S (TS.frameDeriv j)) a := by
    intro a ha
    rw [hXev, hθv a ha, Curves.Local.BoundedCase.derivationToFun_apply_of_mem _ ha, hDj ⟨a, ha⟩]
  have hellX : ∀ M ∈ divisibleValueGroup S.residueField, Statement.monomialLogDerivative S (TS.frameDeriv j) M = TS.frame.logDerivOfMonomial S.frame j M := by
    intro M hM
    unfold Statement.monomialLogDerivative TerminalFrame.logDerivOfMonomial
    rw [hXev, Curves.Local.BoundedCase.derivationToFun_apply_of_mem _ (hF.valuePow_mem M hM), hDj]
  have helR : ∀ g ∈ CS.chart.lattice, TS.frame.logDerivOfMonomial S.frame j g ∈ CS.chart.stageRing S.extendedTower.numBlocks :=
    fr_el_mem_subalgebra hTS j hDj (fun i => (hCS.frameCoeff_integral j).1 i) CS.chart.toBaseChart hc.isBaseChart
  have hEl0 : ∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → S.residueEvalInv (Statement.derivParamResidue S (TS.frameDeriv j) l) = 0 := fun l hl => by
    rw [(hCS.frameDeriv_expansion j).2.1 l hl]; exact ExpansionFormula.lift_zero hSr hL1
  have hBcoF : ∀ l l', CS.connCoeff j l l' ∈ S.liftFieldAlgClosure := (hCS.frameDeriv_expansion j).1.2.2.2.2.2.2.2
  obtain ⟨V0, hV0, hV0e⟩ := frameDeriv_sub_principalPart_memMonomialMulLogDerivations hTS hCS j
  obtain ⟨-, -, -, -, -, -, -, -, -, epN⟩ := hCS.powers_mem_maxIdeal
  have hNpos : 0 < CS.errorExponent := by
    have h0 : 0 ≤ TS.adaptedExponent₂AbsMax := Real.iSup_nonneg fun l => abs_nonneg _
    unfold TerminalChartData.errorExponent; linarith [hCS.completionExponent_large]
  have hNg : CS.errorExponent ∈ divisibleValueGroup S.residueField := RuleLists.mem_divisibleValueGroup_of_mem_Lat hc epN.1
  refine ⟨V0, hV0, by rw [← hV0e]; abel, fun a ha => ?_, fun i L hL => ?_, fun L hL => ?_, helR,
    fun a b l l' hl hl' => ?_, hNpos, hNg, epN.2⟩
  · have haL : a ∈ S.extendedTower.stageField S.frame S.extendedTower.numBlocks := by rw [hLJ']; exact ha
    have hθa : ((θ ⟨a, haL⟩ : S.extendedTower.stageField S.frame S.extendedTower.numBlocks) : Ω) ∈ algClosureInCompletion S.residueField := hLJ'.le (θ ⟨a, haL⟩).2
    have e1 : derivationToFun θ a = TS.frame.scaledFrameAnchor S.frame j a := hθv a ha
    rw [Curves.Local.BoundedCase.derivationToFun_apply_of_mem θ haL] at e1
    refine ⟨e1 ▸ hθa, ?_⟩
    rw [principalPart_up hSr hL1 hDer h7 hD5 hc hMG hML hfp (CS.connCoeff j) θ hθL hθX ha, hθv a ha]
  · rw [principalPart_omega_of_lt hSr hL1 hDer hMG (TS.frameDeriv j) (CS.connCoeff j) L (by omega), hab i L hL,
      hellX _ (hMG L)]
    have : TS.chartExponents CS.completionExponent L = 2 * CS.completionExponent := by
      unfold TerminalSettingData.chartExponents; rw [dif_pos (by omega)]
    rw [this]
  · rw [principalPart_omega_of_le hSr hL1 hDer h7 hD5 hc hMG hML (CS.connCoeff j) L hL, hEl0 L hL, mul_zero, zero_add,
      hellX _ (hMG L)]
  · have h1 : (l : ℕ) - S.numRoots < S.dim - S.numRoots := by have := l.isLt; omega
    have h2 : (l' : ℕ) - S.numRoots < S.dim - S.numRoots := by have := l'.isLt; omega
    have ea : (⟨(l : ℕ) - S.numRoots, h1⟩ : Fin (S.dim - S.numRoots)) = a := Fin.ext (by simp only; omega)
    have eb : (⟨(l' : ℕ) - S.numRoots, h2⟩ : Fin (S.dim - S.numRoots)) = b := Fin.ext (by simp only; omega)
    have hev := hEv j a b l l' hl hl'
    have hMl : TS.chartExponents CS.completionExponent l = CS.completionExponent - TS.adaptedExponent₂ a := by
      unfold TerminalSettingData.chartExponents; rw [dif_neg (by omega)]; rw [ea]
    have hMl' : TS.chartExponents CS.completionExponent l' = CS.completionExponent - TS.adaptedExponent₂ b := by
      unfold TerminalSettingData.chartExponents; rw [dif_neg (by omega)]; rw [eb]
    have hexp : TS.chartExponents CS.completionExponent l' - TS.chartExponents CS.completionExponent l = TS.adaptedExponent₂ a - TS.adaptedExponent₂ b := by rw [hMl, hMl']; ring
    have hg : TS.chartExponents CS.completionExponent l' - TS.chartExponents CS.completionExponent l ∈ divisibleValueGroup S.residueField := sub_mem (hMG l') (hMG l)
    obtain ⟨hXF, hXev'⟩ := ExpansionFormula.xpow_mem_liftFieldAlgClosure_and_eval_xpow hSr hL1 hg
    have hmemF : S.liftedMonomial (TS.chartExponents CS.completionExponent l' - TS.chartExponents CS.completionExponent l) * CS.connCoeff j l l' ∈ S.liftFieldAlgClosure :=
      ExpansionFormula.mul_mem_liftFieldAlgClosure hSr hL1 hXF (hBcoF l l')
    have hevE : S.residueEval (S.liftedMonomial (TS.chartExponents CS.completionExponent l' - TS.chartExponents CS.completionExponent l) * CS.connCoeff j l l') =
        TS.adaptedConnMatrix₂ j a b - if a = b then TS.frame.logDerivOfMonomial S.frame j (TS.adaptedExponent₂ a) else 0 := by
      rw [hSr.residueEval_mul _ hXF.1 _ (hBcoF l l').1, hXev', hev, hexp]
      have hg2 := gauge_monomialDiagonal_apply hF (TS.frame.scaledFrameAnchor S.frame j) (TS.toCoordData.module₂.connMatrixAt (TS.frame.scaledFrameMatrix S.frame j)) TS.adaptedExponent₂
        hTS.adaptedExponent₂_mem_divisibleValueGroup a b
      have hH2 : TS.adaptedConnMatrix₂ j a b = S.frame.valuePow (TS.adaptedExponent₂ a - TS.adaptedExponent₂ b) * TS.toCoordData.module₂.connMatrixAt (TS.frame.scaledFrameMatrix S.frame j) a b +
          (if a = b then TS.frame.scaledFrameAnchor S.frame j (S.frame.valuePow (TS.adaptedExponent₂ a)) / S.frame.valuePow (TS.adaptedExponent₂ a) else 0) := hg2
      rw [hH2]
      unfold TerminalFrame.logDerivOfMonomial
      ring
    refine ⟨DerivationFormula.chartRing_subset_R CS.chart _ ⟨hmemF, ?_⟩, hevE⟩
    rw [hevE]
    refine sub_mem ((hCS.frameCoeff_integral j).2.2.2 a b) ?_
    split_ifs
    · exact helR _ (hCS.exponents_mem_lattice.2.2.1 _)
    · exact zero_mem _

end Foliation.AllRanks.Local.TerminalCase
