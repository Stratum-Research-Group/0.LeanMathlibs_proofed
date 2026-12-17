import Foliation.AllRanks.Local.TerminalCase.HashMainPartLattice
import Foliation.AllRanks.Local.GradedData.GradedLogDerivationExpansion
import Foliation.AllRanks.Local.GradedData.ChartExpansionInstances

universe u

namespace Foliation.AllRanks.Local.LieAlgebroid

set_option linter.style.haveILetI false

open Curves.Local.Derivations Curves.Local.ThickTowers Curves.Local.BoundedCase Curves.LocalToGlobal StrictHenselianSetting RuleLists Foliation.Statement
open GradedData
open DerivationFormula

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {S : StrictHenselianSetting k Ω E}

theorem derivationToFun_mul_of_mem {L : IntermediateField k Ω} (θ : Derivation k L L) {a b : Ω} (ha : a ∈ L) (hb : b ∈ L) :
    derivationToFun θ (a * b) = a * derivationToFun θ b + b * derivationToFun θ a := by
  rw [CodimOne.CurvesInputs.derivationToFun_apply_of_mem θ ha, CodimOne.CurvesInputs.derivationToFun_apply_of_mem θ hb, CodimOne.CurvesInputs.derivationToFun_apply_of_mem θ (L.mul_mem ha hb)]
  have : (⟨a * b, L.mul_mem ha hb⟩ : L) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
  rw [this, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  push_cast; ring

theorem derivationToFun_inv_of_mem {L : IntermediateField k Ω} (θ : Derivation k L L) {a : Ω} (ha : a ∈ L) :
    derivationToFun θ a⁻¹ = -(a⁻¹ * a⁻¹) * derivationToFun θ a := by
  rw [CodimOne.CurvesInputs.derivationToFun_apply_of_mem θ ha, CodimOne.CurvesInputs.derivationToFun_apply_of_mem θ (L.inv_mem ha)]
  have : (⟨a⁻¹, L.inv_mem ha⟩ : L) = (⟨a, ha⟩ : L)⁻¹ := rfl
  rw [this, Derivation.leibniz_inv, smul_eq_mul]
  push_cast; ring

theorem derivationToFun_xpow_eq_xpow_mul (hS : S.IsStandardRings) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    {θ : Derivation k (S.extendedTower.stageField S.frame S.extendedTower.numBlocks) (S.extendedTower.stageField S.frame S.extendedTower.numBlocks)} (hθ : θ ∈ c.logDerivations) {N : ℝ} (hN : N ∈ c.lattice) :
    ∃ g ∈ c.stageRing S.extendedTower.numBlocks, derivationToFun θ (S.frame.valuePow N) = S.frame.valuePow N * g := by
  have hF : S.frame.IsMonomialFrame := hS.frame_standard.2
  have htop : S.extendedTower.stageField S.frame S.extendedTower.numBlocks = algClosureInCompletion S.residueField := hS.extendedTower_spec.2.2.2.2.2.2
  have hΓ : ∀ {N'}, N' ∈ c.lattice → N' ∈ divisibleValueGroup S.residueField := fun h => BaseChart.lat_le_divisibleValueGroup hc.isBaseChart h
  have hmem : ∀ {N'}, N' ∈ c.lattice → S.frame.valuePow N' ∈ S.extendedTower.stageField S.frame S.extendedTower.numBlocks := fun h => by
    rw [htop]; exact hF.valuePow_mem _ (hΓ h)
  induction hN using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨g, hg, hgx⟩ := hθ.2 i ⟨c.monomial i, hmem (AddSubgroup.subset_closure ⟨i, rfl⟩)⟩ rfl
    refine ⟨g, hg, ?_⟩
    rw [CodimOne.CurvesInputs.derivationToFun_apply_of_mem θ (hmem (AddSubgroup.subset_closure ⟨i, rfl⟩))]
    exact hgx
  | zero =>
    refine ⟨0, (c.stageRing _).zero_mem, ?_⟩
    rw [Curves.Local.Derivations.xpow_zero hF, mul_zero, CodimOne.CurvesInputs.derivationToFun_apply_of_mem θ (S.extendedTower.stageField S.frame S.extendedTower.numBlocks).one_mem]
    have : (⟨1, (S.extendedTower.stageField S.frame S.extendedTower.numBlocks).one_mem⟩ : S.extendedTower.stageField S.frame S.extendedTower.numBlocks) = 1 := rfl
    rw [this, Derivation.map_one_eq_zero]; rfl
  | add a b ha hb iha ihb =>
    obtain ⟨ga, hga, ea⟩ := iha
    obtain ⟨gb, hgb, eb⟩ := ihb
    refine ⟨ga + gb, (c.stageRing _).add_mem hga hgb, ?_⟩
    rw [hF.valuePow_add a (hΓ ha) b (hΓ hb), derivationToFun_mul_of_mem θ (hmem ha) (hmem hb), ea, eb]; ring
  | neg a ha iha =>
    obtain ⟨ga, hga, ea⟩ := iha
    refine ⟨-ga, (c.stageRing _).neg_mem hga, ?_⟩
    have h0 : S.frame.valuePow a ≠ 0 := hF.valuePow_ne_zero _ (hΓ ha)
    rw [Curves.Local.Derivations.xpow_neg hF (hΓ ha), derivationToFun_inv_of_mem θ (hmem ha), ea]
    field_simp

theorem xpow_neg_mul_mem_of_monoUnit (hS : S.IsStandardRings) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart) {h : Ω} {j : ℕ} (hj : j ≤ S.extendedTower.numBlocks)
    (hmu : c.IsMonomialTimesUnit j (addValReal h) h) {N : ℝ} (hN : N ∈ divisibleValueGroup S.residueField) (hreq : S.frame.valuePow (addValReal h - N) ∈ c.stageRing 0) :
    S.frame.valuePow (-N) * h ∈ c.stageRing S.extendedTower.numBlocks := by
  have hF : S.frame.IsMonomialFrame := hS.frame_standard.2
  have hv := BaseChart.lat_le_divisibleValueGroup hc.isBaseChart hmu.2.1
  have e : S.frame.valuePow (-N) = S.frame.valuePow (addValReal h - N) * S.frame.valuePow (-addValReal h) := by
    rw [← hF.valuePow_add _ (sub_mem hv hN) _ (neg_mem hv)]; ring_nf
  rw [e, mul_assoc]
  exact (c.stageRing S.extendedTower.numBlocks).mul_mem (TowerChart.R_monotone c (Nat.zero_le _) hreq) (TowerChart.R_monotone c hj hmu.2.2.1)

theorem scaledDerivation_isLogDerivation_and_tower_residue_agree (hSG : IsGradedStandard S) (X : Derivation k E E) (hX : IsLogDerivation S X)
    {fpc : S.CoordIndex → Fin S.dim → E} {aij : Fin S.dim → Fin S.dim → E} {Bco eli : Fin S.dim → Fin S.dim → E}
    {elll : Fin S.dim → Fin S.dim → Fin S.dim → E} (hE : HasCoefficientExpansions S X fpc aij Bco eli elll)
    (hT : ∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → Statement.derivParamResidue S X l = 0)
    {pos blk : Fin S.dim → ℕ} {qlen : ℕ → ℕ} {α : ℕ → ℕ → Ω} (hComp : IsCompanionForm S Bco pos blk qlen α)
    {C M0 : ℝ} {Cq : Ω → ℝ} {c : TowerChart S.frame S.extendedTower} {γ M : ℝ}
    (hCX : ChartHypothesesLinearPattern S X fpc aij Bco eli elll C M0 Cq c pos γ M)
    (θ : Derivation k (S.extendedTower.stageField S.frame S.extendedTower.numBlocks) (S.extendedTower.stageField S.frame S.extendedTower.numBlocks)) (hθL : θ ∈ c.logDerivations)
    (hθ : ∀ h : S.extendedTower.stageField S.frame S.extendedTower.numBlocks, (θ h : Ω) = S.frame.valuePow (-γ) * derivationToFun (Statement.residueDerivation S X) (h : Ω))
    (habH : ∀ i : Fin S.dim, (i : ℕ) < S.numRoots → Statement.derivParamLogResidue S X i ≠ 0 →
      c.IsMonomialTimesUnit S.extendedTower.numBlocks (addValReal (Statement.derivParamLogResidue S X i)) (Statement.derivParamLogResidue S X i) ∧ S.frame.valuePow (addValReal (Statement.derivParamLogResidue S X i) - γ) ∈ c.stageRing 0)
    (hαH : ∀ (l : Fin S.dim) (j : ℕ), S.numRoots ≤ (l : ℕ) → j < qlen (blk l) → α (blk l) j ≠ 0 →
      c.IsMonomialTimesUnit S.extendedTower.numBlocks (addValReal (α (blk l) j)) (α (blk l) j) ∧
      S.frame.valuePow (addValReal (α (blk l) j) - ((qlen (blk l) : ℝ) - j) * γ) ∈ c.stageRing 0)
    (hpos : 0 < M - S.errorExponent C (S.centreBound Cq c.dataPairs) γ - γ)
    (hxM : S.frame.valuePow (M - S.errorExponent C (S.centreBound Cq c.dataPairs) γ - γ) ∈ c.stageRing 0) :
    S.liftedMonomial (-γ) • X ∈ S.chartLogDerivations c (blockExponents S pos γ M) ∧ ∀ p : S.extendedTower.Index,
      S.liftedMonomial (-γ) * X (S.residueEvalInv (c.normalizedCoord p)) - S.residueEvalInv (S.frame.valuePow (-γ) * derivationToFun (Statement.residueDerivation S X) (c.normalizedCoord p)) ∈ S.chartScaledHenselization c (blockExponents S pos γ M) ∧
      ‖S.residueEval (S.liftedMonomial (-γ) * X (S.residueEvalInv (c.normalizedCoord p)) - S.residueEvalInv (S.frame.valuePow (-γ) * derivationToFun (Statement.residueDerivation S X) (c.normalizedCoord p)))‖ < 1 := by
  classical
  have hS := hSG.toIsStandardRings
  have h1 : CoefficientFieldLifts S := RuleLists.coefficientFieldLifts_of_toIsStandardRings hS
  obtain ⟨h1C, h7, h10'⟩ := monomialExpansionFacts_chartRingsRegularHenselisation_chartDerivationLatticeBasis_of_toIsStandardRings hS
  have hL2 := CodimOne.CurvesInputs.valuationRingPreimageHenselian_of_isStandardRings hS
  have hD5 := CodimOne.CurvesInputs.chartScaledHenselizationIsRegular_of_coefficientFieldLifts_of_chartDerivationLatticeBasis hS h1 h1C h7 h10'
  have hDer : DualDerivationsExist S := CodimOne.CurvesInputs.dualDerivationsExist_of_coefficientFieldLifts S hS h1
  have hF : S.frame.IsMonomialFrame := hS.frame_standard.2
  have htop : S.extendedTower.stageField S.frame S.extendedTower.numBlocks = algClosureInCompletion S.residueField := hS.extendedTower_spec.2.2.2.2.2.2
  have hTw : S.extendedTower.IsBlockTower S.frame := hS.extendedTower_spec.2.2.2.2.2.1
  obtain ⟨hc, hCqOK, hL5, hCΓ, hC0, hM0Γ, hM00, hγΓ, hMΓ, hM0le, hCL, hCTL, hM0L, hML, hγL, hEp1, hposlt, hlist⟩ :=
    id hCX
  set Mv := blockExponents S pos γ M with hMvdef
  have hMvL : ∀ i, Mv i ∈ c.lattice := by
    intro i
    simp only [hMvdef, blockExponents]
    split_ifs
    · rw [two_mul]; exact add_mem hML hML
    · refine add_mem hML ?_
      rw [← nsmul_eq_mul]; exact nsmul_mem hγL _
  have hMvΓ : ∀ i, Mv i ∈ divisibleValueGroup S.residueField := fun i => BaseChart.lat_le_divisibleValueGroup hc.isBaseChart (hMvL i)
  have hMvl : ∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → Mv l = M + pos l * γ := fun l hl => by
    simp only [hMvdef, blockExponents]; rw [if_neg (by omega)]
  have hRJ : ∀ a ∈ c.stageRing S.extendedTower.numBlocks, a ∈ algClosureInCompletion S.residueField ∧ ‖a‖ ≤ 1 := fun a ha => by
    have := ((h7 S.extendedTower hTw c hc).2 S.extendedTower.numBlocks le_rfl).1 ha
    exact ⟨htop ▸ this.1, this.2⟩
  have hupR : ∀ {a}, a ∈ c.stageRing S.extendedTower.numBlocks → S.residueEvalInv a ∈ S.chartScaledHenselization c Mv := fun ha => CodimOne.CurvesInputs.up_mem_R h1 hS h7 hc Mv ha
  have hMvL' : ∀ i, Mv i ∈ divisibleValueGroup S.residueField ∧ Mv i ∈ c.lattice := fun i => ⟨hMvΓ i, hMvL i⟩
  have hRO := CodimOne.CurvesInputs.R_le_Osh hS hL2 hD5 hc hMvL'
  have hfp : ∀ p, Statement.derivCoordCoeff S X p ∈ S.strictHenselization := fun p => hS.kummerNormalization_le (CodimOne.CurvesInputs.derivCoordCoeff_mem_Osharp hS hX.1 p)

  have hCTΓ : S.centreBound Cq c.dataPairs ∈ divisibleValueGroup S.residueField := BaseChart.lat_le_divisibleValueGroup hc.isBaseChart hCTL
  have hC2Γ : S.errorExponent C (S.centreBound Cq c.dataPairs) γ ∈ divisibleValueGroup S.residueField := by
    unfold errorExponent
    refine add_mem (add_mem hCΓ hCTΓ) ?_
    rw [show (2 * (S.dim : ℝ) * |γ|) = ((2 * S.dim : ℕ) : ℝ) * |γ| by push_cast; ring, ← nsmul_eq_mul]
    exact nsmul_mem (by rcases abs_choice γ with h | h <;> rw [h]; exacts [hγΓ, neg_mem hγΓ]) _
  set g := S.liftedMonomial (-γ) with hgdef
  have hgF : g ∈ S.liftFieldAlgClosure := (ExpansionFormula.xpow_mem_liftFieldAlgClosure_and_eval_xpow hS h1 (neg_mem hγΓ)).1
  have hgev : S.residueEval g = S.frame.valuePow (-γ) := (ExpansionFormula.xpow_mem_liftFieldAlgClosure_and_eval_xpow hS h1 (neg_mem hγΓ)).2

  obtain ⟨V1, hV1, hXV1⟩ := chartExpansionLinearExponents S hSG X ⟨1, S.strictHenselization.one_mem, X, hX, (one_smul _ _).symm⟩
    fpc aij Bco eli elll hE C M0 Cq c pos γ M hCX
  set N := M - S.errorExponent C (S.centreBound Cq c.dataPairs) γ - γ with hNdef
  have hNΓ : N ∈ divisibleValueGroup S.residueField := sub_mem (sub_mem hMΓ hC2Γ) hγΓ
  have hXN : S.liftedMonomial N ∈ S.chartScaledHenselization c Mv := hupR (TowerChart.R_monotone c (Nat.zero_le _) hxM)
  have hgX : g * S.liftedMonomial (M - S.errorExponent C (S.centreBound Cq c.dataPairs) γ) = S.liftedMonomial N := by
    rw [hgdef, ← X_add_of_coefficientFieldLifts_of_isStdRg h1 hS (neg_mem hγΓ) (sub_mem hMΓ hC2Γ), hNdef]; ring_nf
  have hsplit : g • X = g • principalPart S X Bco Mv + S.liftedMonomial N • V1 := by
    have e1 : X = principalPart S X Bco Mv + (X - principalPart S X Bco Mv) := by abel
    conv_lhs => rw [e1]
    rw [smul_add, hXV1, smul_smul, hgX]
  have hRk : ∀ x ∈ S.chartScaledHenselization c Mv, S.residueEval x ∈ c.stageRing S.extendedTower.numBlocks := fun x hx =>
    ((towerChartRing_mem_of_toIsStandardRings hS h1C h7 h10' c hc Mv hMvL').1 x hx).2
  have hLJ : ∀ {a : Ω}, a ∈ algClosureInCompletion S.residueField → a ∈ S.extendedTower.stageField S.frame S.extendedTower.numBlocks := fun ha => by rw [htop]; exact ha
  have hθval : ∀ {a : Ω}, a ∈ algClosureInCompletion S.residueField → derivationToFun θ a = S.frame.valuePow (-γ) * derivationToFun (Statement.residueDerivation S X) a := fun ha => by
    rw [CodimOne.CurvesInputs.derivationToFun_apply_of_mem θ (hLJ ha), hθ]
  have hXevK : ∀ a, derivationToFun (Statement.residueDerivation S X) a ∈ algClosureInCompletion S.residueField := fun a => CodimOne.CurvesInputs.derivationToFun_mem_intermediateField (Statement.residueDerivation S X) a
  have hup_mul : ∀ {a : Ω}, a ∈ algClosureInCompletion S.residueField → g * S.residueEvalInv a = S.residueEvalInv (S.frame.valuePow (-γ) * a) := fun ha => by
    rw [hgdef, show S.liftedMonomial (-γ) = S.residueEvalInv (S.frame.valuePow (-γ)) from rfl,
      ExpansionFormula.lift_mul hS h1 (hF.valuePow_mem _ (neg_mem hγΓ)) ha]

  have hellR : ∀ N' ∈ c.lattice, Statement.monomialLogDerivative S X N' ∈ algClosureInCompletion S.residueField ∧ S.residueEvalInv (S.frame.valuePow (-γ) * Statement.monomialLogDerivative S X N') ∈ S.chartScaledHenselization c Mv := by
    intro N' hN'
    have hN'Γ := BaseChart.lat_le_divisibleValueGroup hc.isBaseChart hN'
    have hx0 : S.frame.valuePow N' ≠ 0 := hF.valuePow_ne_zero _ hN'Γ
    have hxK : S.frame.valuePow N' ∈ algClosureInCompletion S.residueField := hF.valuePow_mem _ hN'Γ
    refine ⟨div_mem (hXevK _) hxK, ?_⟩
    obtain ⟨gN, hgN, hgNe⟩ := derivationToFun_xpow_eq_xpow_mul hS hc hθL hN'
    have e1 : S.frame.valuePow (-γ) * Statement.monomialLogDerivative S X N' = gN := by
      unfold Statement.monomialLogDerivative
      rw [← mul_div_assoc, ← hθval hxK, hgNe, mul_div_cancel_left₀ _ hx0]
    rw [e1]; exact hupR hgN

  have habK : ∀ i : Fin S.dim, (i : ℕ) < S.numRoots → Statement.derivParamLogResidue S X i ∈ algClosureInCompletion S.residueField := by
    intro i hi
    obtain ⟨gi, hgi, hXgi⟩ := hX.2 i hi
    unfold Statement.derivParamLogResidue Statement.derivParamLogCoeff
    by_cases hn0 : S.regularParams i = 0
    · rw [hn0, div_zero]; exact hS.residueEval_mem _ S.strictHenselization.zero_mem
    · rw [hXgi, mul_div_cancel_left₀ _ hn0]; exact hS.residueEval_mem _ (hS.kummerNormalization_le hgi)
  have hcoefI : ∀ i : Fin S.dim, (i : ℕ) < S.numRoots →
      g * (S.residueEvalInv (Statement.derivParamLogResidue S X i) - S.residueEvalInv (Statement.monomialLogDerivative S X (Mv i))) ∈ S.chartScaledHenselization c Mv := by
    intro i hi
    rw [mul_sub, hup_mul (habK i hi), hup_mul (hellR _ (hMvL i)).1]
    refine sub_mem ?_ (hellR _ (hMvL i)).2
    by_cases ha0 : Statement.derivParamLogResidue S X i = 0
    · rw [ha0, mul_zero, ExpansionFormula.lift_zero hS h1]; exact zero_mem _
    · exact hupR (xpow_neg_mul_mem_of_monoUnit hS hc le_rfl (habH i hi ha0).1 hγΓ (habH i hi ha0).2)

  have hBterm : ∀ l l' : Fin S.dim, S.numRoots ≤ (l : ℕ) → S.numRoots ≤ (l' : ℕ) →
      g * S.liftedMonomial (Mv l' - Mv l) * Bco l l' ∈ S.chartScaledHenselization c Mv := by
    intro l l' hl hl'
    have hdiff : Mv l' - Mv l = ((pos l' : ℝ) - pos l) * γ := by rw [hMvl l' hl', hMvl l hl]; ring
    rw [hComp.2 l l' hl hl']
    split_ifs with hq hbp hb
    · rw [mul_one, hdiff, show ((pos l' : ℝ) - pos l) * γ = γ by rw [hbp.2]; push_cast; ring, hgdef,
        ← X_add_of_coefficientFieldLifts_of_isStdRg h1 hS (neg_mem hγΓ) hγΓ, neg_add_cancel, X_zero_of_coefficientFieldLifts_of_isStdRg h1 hS]
      exact one_mem _
    · rw [mul_zero]; exact zero_mem _
    · have hql : pos l + 1 = qlen (blk l) := le_antisymm (hComp.1.1 l hl) (not_lt.1 hq)
      have hjl : pos l' < qlen (blk l) := hb ▸ hComp.1.1 l' hl'
      have hNq : ((qlen (blk l) : ℝ) - (pos l' : ℕ)) * γ ∈ divisibleValueGroup S.residueField := by
        rw [show ((qlen (blk l) : ℝ) - (pos l' : ℕ)) = ((qlen (blk l) - pos l' : ℕ) : ℝ) by
          rw [Nat.cast_sub hjl.le], ← nsmul_eq_mul]
        exact nsmul_mem hγΓ _
      have e2 : g * S.liftedMonomial (Mv l' - Mv l) = S.liftedMonomial (-(((qlen (blk l) : ℝ) - (pos l' : ℕ)) * γ)) := by
        rw [hgdef, ← X_add_of_coefficientFieldLifts_of_isStdRg h1 hS (neg_mem hγΓ) (hdiff ▸ sub_mem (hMvΓ l') (hMvΓ l)), hdiff]
        congr 1
        have : (qlen (blk l) : ℝ) = pos l + 1 := by rw [← hql]; push_cast; ring
        rw [this]; ring
      rw [e2]
      by_cases hα0 : α (blk l) (pos l') = 0
      · rw [hα0, ExpansionFormula.lift_zero hS h1, neg_zero, mul_zero]; exact zero_mem _
      · obtain ⟨hmu, hreq⟩ := hαH l (pos l') hl hjl hα0
        have hv := BaseChart.lat_le_divisibleValueGroup hc.isBaseChart hmu.2.1
        have hαK : α (blk l) (pos l') ∈ algClosureInCompletion S.residueField := by
          have e3 : α (blk l) (pos l') = S.frame.valuePow (addValReal (α (blk l) (pos l'))) *
              (S.frame.valuePow (-addValReal (α (blk l) (pos l'))) * α (blk l) (pos l')) := by
            rw [← mul_assoc, ← hF.valuePow_add _ hv _ (neg_mem hv), add_neg_cancel, Curves.Local.Derivations.xpow_zero hF, one_mul]
          rw [e3]; exact mul_mem (hF.valuePow_mem _ hv) (hRJ _ hmu.2.2.1).1
        rw [mul_neg, show S.liftedMonomial (-(((qlen (blk l) : ℝ) - (pos l' : ℕ)) * γ)) =
          S.residueEvalInv (S.frame.valuePow (-(((qlen (blk l) : ℝ) - (pos l' : ℕ)) * γ))) from rfl,
          ← ExpansionFormula.lift_mul hS h1 (hF.valuePow_mem _ (neg_mem hNq)) hαK]
        exact neg_mem (hupR (xpow_neg_mul_mem_of_monoUnit hS hc le_rfl hmu hNq hreq))
    · rw [mul_zero]; exact zero_mem _
  have hcoefL : ∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → g * (S.liftedMonomial (-(Mv l)) * S.residueEvalInv (Statement.derivParamResidue S X l) +
      (∑ l' : Fin S.dim, if S.numRoots ≤ (l' : ℕ) then S.liftedMonomial (Mv l' - Mv l) * Bco l l' * S.scaledParam Mv l' else 0) -
      S.residueEvalInv (Statement.monomialLogDerivative S X (Mv l)) * S.scaledParam Mv l) ∈ S.chartScaledHenselization c Mv := by
    intro l hl
    rw [hT l hl, ExpansionFormula.lift_zero hS h1, mul_zero, zero_add, mul_sub, Finset.mul_sum]
    refine sub_mem (sum_mem fun l' _ => ?_) ?_
    · split_ifs with hl'
      · rw [← mul_assoc, ← mul_assoc]
        exact mul_mem (hBterm l l' hl hl') (omega_mem_henselRing c Mv l')
      · rw [mul_zero]; exact zero_mem _
    · rw [← mul_assoc, hup_mul (hellR _ (hMvL l)).1]
      exact mul_mem (hellR _ (hMvL l)).2 (omega_mem_henselRing c Mv l)

  have hτlift : CodimOne.CurvesInputs.IsLiftOfResidueMap S (g • TerminalCase.derivationTauPart S X Mv) (derivationToFun θ) := by
    intro h hh
    obtain ⟨t1, t2⟩ := TerminalCase.derivationTauPart_lifts hS h1 hDer hfp hMvΓ h hh
    rw [Derivation.smul_apply, smul_eq_mul]
    refine ⟨ExpansionFormula.mul_mem_liftFieldAlgClosure hS h1 hgF t1, ?_⟩
    rw [hS.residueEval_mul _ hgF.1 _ t1.1, hgev, t2, hθval (hS.residueEval_mem _ hh.1)]
  have hτkill : ∀ i, (g • TerminalCase.derivationTauPart S X Mv) (S.scaledParam Mv i) = 0 := fun i => by
    rw [Derivation.smul_apply, TerminalCase.derivationTauPart_omega hS h1 hDer X hMvΓ i, smul_zero]
  have hτR : ∀ s ∈ S.chartScaledHenselization c Mv, (g • TerminalCase.derivationTauPart S X Mv) s ∈ S.chartScaledHenselization c Mv :=
    ExpansionFormula.derivation_mapsTo_chartRing hS h1 hDer h7 hD5 hc hMvΓ hMvL _
      (fun x hx => DerivationFormula.chartRing_subset_R c Mv (CodimOne.CurvesInputs.apply_mem_chartRing_of_isLiftOfResidueMap hS h7 hc h1 hτlift hθL hx))
      (fun j => by rw [hτkill]; exact zero_mem _)
  have hA : g • TerminalCase.derivationTauPart S X Mv ∈ S.chartLogDerivations c Mv :=
    CodimOne.CurvesInputs.mem_logDerivations_R_of_isLiftOfResidueMap hS h7 hc h1 hτlift hθL Mv hτkill hτR
  have hD1 : g • principalPart S X Bco Mv ∈ S.chartLogDerivations c Mv := by
    unfold principalPart
    rw [smul_add, smul_add]
    refine DerivationFormula.add_mem_logDerivations (DerivationFormula.add_mem_logDerivations hA ?_) ?_
    · rw [Finset.smul_sum]
      refine DerivationFormula.sum_mem_logDerivations _ _ fun i _ => ?_
      split_ifs with hi
      · rw [smul_smul, ← mul_assoc, mul_smul]
        exact DerivationFormula.smul_mem_logDerivations (hcoefI i hi) (ExpansionFormula.omega_smul_scaledParamDerivation_mem_chartLogDerivations hS h1 hDer h7 hD5 hc hMvΓ hMvL i hi)
      · rw [smul_zero]; exact DerivationFormula.zero_mem_logDerivations
    · rw [Finset.smul_sum]
      refine DerivationFormula.sum_mem_logDerivations _ _ fun l _ => ?_
      split_ifs with hl
      · rw [smul_smul]
        exact DerivationFormula.smul_mem_logDerivations (hcoefL l hl) (ExpansionFormula.scaledParamDerivation_mem_chartLogDerivations_of_le hS h1 hDer h7 hD5 hc hMvΓ hMvL l hl)
      · rw [smul_zero]; exact DerivationFormula.zero_mem_logDerivations
  refine ⟨by rw [hsplit]; exact DerivationFormula.add_mem_logDerivations hD1 (DerivationFormula.smul_mem_logDerivations hXN hV1), fun p => ?_⟩

  have huJ : c.normalizedCoord p ∈ c.stageRing S.extendedTower.numBlocks := TowerChart.u_mem_R_length c p
  have huK : c.normalizedCoord p ∈ algClosureInCompletion S.residueField := (hRJ _ huJ).1
  have hupu : S.residueEvalInv (c.normalizedCoord p) ∈ S.chartScaledHenselization c Mv := hupR huJ
  have hupF : S.residueEvalInv (c.normalizedCoord p) ∈ S.liftFieldAlgClosure := (ExpansionFormula.lift_mem_liftFieldAlgClosure_and_eval_lift hS h1 huK).1
  have hhash : principalPart S X Bco Mv (S.residueEvalInv (c.normalizedCoord p)) = S.residueEvalInv (derivationToFun (Statement.residueDerivation S X) (c.normalizedCoord p)) := by
    have h0 : ∀ i, S.scaledParamDerivation Mv i (S.residueEvalInv (c.normalizedCoord p)) = 0 := fun i => ExpansionFormula.scaledParamDerivation_eq_zero_of_mem_liftFieldAlgClosure hS h1 hDer hMvΓ i hupF
    obtain ⟨t1, t2⟩ := TerminalCase.derivationTauPart_lifts hS h1 hDer hfp hMvΓ _ hupF
    change (TerminalCase.derivationTauPart S X Mv + _ + _) (S.residueEvalInv (c.normalizedCoord p)) = _
    rw [Derivation.add_apply, Derivation.add_apply, Curves.LocalToGlobal.derivation_finsetSum_apply, Curves.LocalToGlobal.derivation_finsetSum_apply]
    have e1 : ∀ i ∈ (Finset.univ : Finset (Fin S.dim)),
        (if (i : ℕ) < S.numRoots then ((S.residueEvalInv (Statement.derivParamLogResidue S X i) - S.residueEvalInv (Statement.monomialLogDerivative S X (Mv i))) * S.scaledParam Mv i) • S.scaledParamDerivation Mv i
          else (0 : Derivation k E E)) (S.residueEvalInv (c.normalizedCoord p)) = 0 := fun i _ => by
      split_ifs
      · rw [Derivation.smul_apply, h0, smul_zero]
      · rfl
    have e2 : ∀ l ∈ (Finset.univ : Finset (Fin S.dim)),
        (if S.numRoots ≤ (l : ℕ) then (S.liftedMonomial (-(Mv l)) * S.residueEvalInv (Statement.derivParamResidue S X l) +
            (∑ l' : Fin S.dim, if S.numRoots ≤ (l' : ℕ) then S.liftedMonomial (Mv l' - Mv l) * Bco l l' * S.scaledParam Mv l' else 0) -
            S.residueEvalInv (Statement.monomialLogDerivative S X (Mv l)) * S.scaledParam Mv l) • S.scaledParamDerivation Mv l
          else (0 : Derivation k E E)) (S.residueEvalInv (c.normalizedCoord p)) = 0 := fun l _ => by
      split_ifs
      · rw [Derivation.smul_apply, h0, smul_zero]
      · rfl
    rw [Finset.sum_eq_zero e1, Finset.sum_eq_zero e2, add_zero, add_zero]
    rw [(ExpansionFormula.lift_mem_liftFieldAlgClosure_and_eval_lift hS h1 huK).2] at t2
    rw [← ExpansionFormula.lift_eval hS h1 t1, t2]
  have hval : S.liftedMonomial (-γ) * X (S.residueEvalInv (c.normalizedCoord p)) =
      S.residueEvalInv (S.frame.valuePow (-γ) * derivationToFun (Statement.residueDerivation S X) (c.normalizedCoord p)) + S.liftedMonomial N * V1 (S.residueEvalInv (c.normalizedCoord p)) := by
    have := congrArg (fun D : Derivation k E E => D (S.residueEvalInv (c.normalizedCoord p))) hsplit
    simp only [Derivation.add_apply, Derivation.smul_apply, smul_eq_mul] at this
    rw [← hgdef, this, hhash, hup_mul (hXevK _)]
  rw [hval, add_sub_cancel_left]
  have hVu : V1 (S.residueEvalInv (c.normalizedCoord p)) ∈ S.chartScaledHenselization c Mv := hV1.1 _ hupu
  refine ⟨mul_mem hXN hVu, ?_⟩
  have hXNF : S.liftedMonomial N ∈ S.liftFieldAlgClosure := (ExpansionFormula.xpow_mem_liftFieldAlgClosure_and_eval_xpow hS h1 hNΓ).1
  rw [hS.residueEval_mul _ hXNF.1 _ (hRO hVu), (ExpansionFormula.xpow_mem_liftFieldAlgClosure_and_eval_xpow hS h1 hNΓ).2, norm_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (GradedData.norm_xpow_lt_one_of_pos hF hNΓ hpos)
    (hRJ _ (hRk _ hVu)).2

end Foliation.AllRanks.Local.LieAlgebroid
