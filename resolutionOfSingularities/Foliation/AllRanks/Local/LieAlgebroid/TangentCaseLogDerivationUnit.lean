import Foliation.AllRanks.Local.LieAlgebroid.TangentCaseRescaling

universe u

namespace Foliation.AllRanks.Local.LieAlgebroid

open Curves.Local.Derivations Curves.Local.BoundedCase Curves.LocalToGlobal StrictHenselianSetting GradedData RuleLists Foliation.Statement
open DerivationFormula

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {S : StrictHenselianSetting k Ω E}

theorem rescaled_mem_lam_and_isUnit_apply_up (hS : S.IsStandardRings) {X : Derivation k E E} (hX : IsLogDerivation S X)
    (hT : ∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → Statement.derivParamResidue S X l = 0)
    {fpc : S.CoordIndex → Fin S.dim → E} {aij : Fin S.dim → Fin S.dim → E} {Bco eli : Fin S.dim → Fin S.dim → E}
    {elll : Fin S.dim → Fin S.dim → Fin S.dim → E} (hE : HasCoefficientExpansions S X fpc aij Bco eli elll)
    {C : ℝ} {Cq : Ω → ℝ} {c : TowerChart S.frame S.extendedTower} {Mv : Fin S.dim → ℝ} {Mb γ : ℝ}
    (hc : c.IsTowerChart) (hCq : S.IsCentreBoundAdmissible Cq) (hReq : S.ChartMeetsDynamicRequirements Cq c) (hCG : C ∈ divisibleValueGroup S.residueField)
    (hEpCT : S.frame.valuePow (S.centreBound Cq c.dataPairs) ∈ c.stageRing 0)
    (hEpq : ∀ p : S.extendedTower.Index, S.frame.valuePow (S.centreBound Cq c.dataPairs - c.radius p - Cq (c.center p)) ∈ c.stageRing 0)
    (hMv1 : ∀ i : Fin S.dim, (i : ℕ) < S.numRoots → Mv i = 2 * Mb)
    (hMv2 : ∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → Mv l = Mb)
    (hMbL : Mb ∈ c.lattice) (hMb0 : 0 ≤ Mb) (hxMb : S.frame.valuePow Mb ∈ c.stageRing 0)
    (hlist : ∀ h, ((∃ p j, h = fpc p j) ∨ (∃ i j, h = aij i j) ∨ (∃ l i, h = eli l i) ∨
      (∃ l l' l'', h = elll l l' l'')) → S.liftedMonomial C * h ∈ S.chartScaledHenselization c Mv)
    (hN : S.frame.valuePow (Mb - C - S.centreBound Cq c.dataPairs) ∈ c.stageRing 0) (hNpos : 0 < Mb - C - S.centreBound Cq c.dataPairs)
    (hγ : γ ∈ divisibleValueGroup S.residueField) (hxγ : S.frame.valuePow (-γ) ∈ c.stageRing 0)
    (θ : Derivation k (S.extendedTower.stageField S.frame S.extendedTower.numBlocks) (S.extendedTower.stageField S.frame S.extendedTower.numBlocks)) (hθ : θ ∈ c.logDerivations)
    (hθX : ∀ a ∈ algClosureInCompletion S.residueField, derivationToFun θ a = S.frame.valuePow (-γ) * derivationToFun (Statement.residueDerivation S X) a)
    (habar : ∀ i : Fin S.dim, (i : ℕ) < S.numRoots → S.frame.valuePow (-γ) * Statement.derivParamLogResidue S X i ∈ c.stageRing S.extendedTower.numBlocks)
    (hBco : ∀ l l', S.frame.valuePow (-γ) * S.residueEval (Bco l l') ∈ c.stageRing S.extendedTower.numBlocks) :
    MemMonomialMulLogDerivations (S.chartScaledHenselization c Mv) (S.chartBoundary c Mv) (S.liftedMonomial γ) X ∧
    ∀ a ∈ c.stageRing S.extendedTower.numBlocks, derivationToFun θ a ∈ c.stageRing S.extendedTower.numBlocks → derivationToFun θ a ≠ 0 → (derivationToFun θ a)⁻¹ ∈ c.stageRing S.extendedTower.numBlocks →
      IsUnitInSubalgebra (S.chartScaledHenselization c Mv) (S.liftedMonomial (-γ) * X (S.residueEvalInv a)) := by
  have hL1 := GradedData.coefficientFieldLifts_of_toIsStandardRings hS
  obtain ⟨hC1, h7S, h10S⟩ := monomialExpansionFacts_chartRingsRegularHenselisation_chartDerivationLatticeBasis_of_toIsStandardRings hS
  have hDer := CodimOne.CurvesInputs.dualDerivationsExist_of_coefficientFieldLifts S hS hL1
  have hD5 := CodimOne.CurvesInputs.chartScaledHenselizationIsRegular_of_coefficientFieldLifts_of_chartDerivationLatticeBasis hS hL1 hC1 h7S h10S
  have hF := frame_isMonomialFrame hS
  have hlatG : ∀ x ∈ c.lattice, x ∈ divisibleValueGroup S.residueField := EvalLiftAlgebra.lat_le_divisibleValueGroup hc
  have hMbG := hlatG _ hMbL
  have hxR0add : ∀ {a b : ℝ}, a ∈ divisibleValueGroup S.residueField → b ∈ divisibleValueGroup S.residueField → S.frame.valuePow a ∈ c.stageRing 0 → S.frame.valuePow b ∈ c.stageRing 0 →
      S.frame.valuePow (a + b) ∈ c.stageRing 0 := fun ha hb hA hB => xpow_add_mem_chartRing hS c ha hb hA hB
  have hMvL : ∀ i, Mv i ∈ c.lattice := fun i => by
    by_cases hi : (i : ℕ) < S.numRoots
    · rw [hMv1 i hi, two_mul]; exact add_mem hMbL hMbL
    · rw [hMv2 i (not_lt.1 hi)]; exact hMbL
  have hMvG : ∀ i, Mv i ∈ divisibleValueGroup S.residueField := fun i => hlatG _ (hMvL i)
  have hMvGL : ∀ i, Mv i ∈ divisibleValueGroup S.residueField ∧ Mv i ∈ c.lattice := fun i => ⟨hMvG i, hMvL i⟩
  have hMvR0 : ∀ i, S.frame.valuePow |Mv i| ∈ c.stageRing 0 := fun i => by
    by_cases hi : (i : ℕ) < S.numRoots
    · rw [hMv1 i hi, abs_of_nonneg (by linarith), two_mul]; exact hxR0add hMbG hMbG hxMb hxMb
    · rw [hMv2 i (not_lt.1 hi), abs_of_nonneg hMb0]; exact hxMb
  obtain ⟨hRsub, -, -⟩ := towerChartRing_mem_of_toIsStandardRings hS hC1 h7S h10S c hc Mv hMvGL
  set R := S.chartScaledHenselization c Mv with hRdef
  set CT := S.centreBound Cq c.dataPairs with hCTdef
  have hCTG : CT ∈ divisibleValueGroup S.residueField := ChartDerivationExponent.CT_mem_divisibleValueGroup hCq hc
  have hXR0 : ∀ {N' : ℝ}, N' ∈ divisibleValueGroup S.residueField → S.frame.valuePow N' ∈ c.stageRing 0 → S.liftedMonomial N' ∈ R := fun _ h0 =>
    DerivationFormula.chartRing_subset_R c Mv (GradedData.up_mem_chartRing hS hL1 h7S hc (c.R_mono (Nat.zero_le _) h0))
  have hupR : ∀ {a : Ω}, a ∈ c.stageRing S.extendedTower.numBlocks → S.residueEvalInv a ∈ R := fun ha => DerivationFormula.chartRing_subset_R c Mv (GradedData.up_mem_chartRing hS hL1 h7S hc ha)
  have hOL : ∀ {a : Ω}, a ∈ c.stageRing S.extendedTower.numBlocks → ‖a‖ ≤ 1 := fun ha =>
    (((h7S S.extendedTower (tower_isTower hS) c hc).2 S.extendedTower.numBlocks le_rfl).1 ha).2
  set s := S.liftedMonomial (-γ) with hsdef
  have hsR : s ∈ R := hXR0 (neg_mem hγ) hxγ
  have hsO : s ∈ S.strictHenselization := TerminalCase.X_mem_Osh_setting S (-γ)
  have hfpO : ∀ p, Statement.derivCoordCoeff S X p ∈ S.strictHenselization := fun p => hS.kummerNormalization_le (CodimOne.CurvesInputs.derivCoordCoeff_mem_Osharp hS hX.1 p)
  set Y : Derivation k E E := s • X with hYdef
  have hfpY : ∀ p, Statement.derivCoordCoeff S Y p ∈ S.strictHenselization := fun p => by rw [derivCoordCoeff_smul]; exact S.strictHenselization.mul_mem hsO (hfpO p)
  have hEY := hasCoefficientExpansions_smul hS hX (neg_mem hγ) hT hE

  set N := Mb - C - CT with hNdef
  have hNG : N ∈ divisibleValueGroup S.residueField := sub_mem (sub_mem hMbG hCG) hCTG
  have hrem : ∀ Nr ∈ remainderExponents S C CT Mv, S.frame.valuePow (Nr - N) ∈ c.stageRing 0 := by
    have h0 : S.frame.valuePow 0 ∈ c.stageRing 0 := by rw [Curves.Local.Derivations.xpow_zero hF]; exact (c.stageRing 0).one_mem
    rintro Nr (((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨i, l, hi, hl, rfl⟩) | ⟨l, l', l'', hl, hl', hl'', rfl⟩)
    · by_cases hj : (j : ℕ) < S.numRoots
      · rw [hMv1 j hj, show 2 * Mb - C - CT - N = Mb by rw [hNdef]; ring]; exact hxMb
      · rw [hMv2 j (not_lt.1 hj), show Mb - C - CT - N = 0 by rw [hNdef]; ring]; exact h0
    · by_cases hj : (j : ℕ) < S.numRoots
      · rw [hMv1 j hj, show 2 * Mb - C - N = Mb + CT by rw [hNdef]; ring]
        exact hxR0add hMbG hCTG hxMb hEpCT
      · rw [hMv2 j (not_lt.1 hj), show Mb - C - N = CT by rw [hNdef]; ring]; exact hEpCT
    · rw [hMv1 i hi, hMv2 l hl, show 2 * Mb - Mb - C - N = CT by rw [hNdef]; ring]; exact hEpCT
    · rw [hMv2 l hl, hMv2 l' hl', hMv2 l'' hl'', show Mb + Mb - Mb - C - N = CT by rw [hNdef]; ring]
      exact hEpCT
  have hmulC : ∀ h, S.liftedMonomial C * h ∈ R → S.liftedMonomial C * (s * h) ∈ R := fun h hh => by
    rw [mul_left_comm]; exact R.mul_mem hsR hh
  obtain ⟨V, hV, hYV⟩ := TerminalCase.sub_principalPart_memMonomialMulLogDerivations_of_hasCoefficientExpansions hS Y hfpY hEY hc hCq hReq hCG hEpCT hEpq hMvL
    (fun p j => hmulC _ (hlist _ (Or.inl ⟨p, j, rfl⟩)))
    (fun i j => hmulC _ (hlist _ (Or.inr (Or.inl ⟨i, j, rfl⟩))))
    (fun l i => hmulC _ (hlist _ (Or.inr (Or.inr (Or.inl ⟨l, i, rfl⟩)))))
    (fun l l' l'' => hmulC _ (hlist _ (Or.inr (Or.inr (Or.inr ⟨l, l', l'', rfl⟩))))) hNG hrem

  have hθY : ∀ a ∈ algClosureInCompletion S.residueField, derivationToFun θ a = derivationToFun (Statement.residueDerivation S Y) a := fun a ha => by
    rw [hθX a ha, residueDerivation_smul hS hX (neg_mem hγ) ha]
  have hell : ∀ i, S.residueEvalInv (Statement.monomialLogDerivative S Y (Mv i)) ∈ R := by
    intro i
    have hxK : S.frame.valuePow (Mv i) ∈ algClosureInCompletion S.residueField := hF.valuePow_mem _ (hMvG i)
    have e : Statement.monomialLogDerivative S Y (Mv i) = derivationToFun θ (S.frame.valuePow (Mv i)) / S.frame.valuePow (Mv i) := by
      unfold Statement.monomialLogDerivative; rw [hθY _ hxK]
    rw [e]; exact hupR (logDeriv_xpow_mem_chart hS hc hθ (hMvL i) (hMvG i) (hMvR0 i))
  have hI : ∀ i : Fin S.dim, (i : ℕ) < S.numRoots → S.residueEvalInv (Statement.derivParamLogResidue S Y i) - S.residueEvalInv (Statement.monomialLogDerivative S Y (Mv i)) ∈ R := by
    intro i hi
    have haO : Statement.derivParamLogCoeff S X i ∈ S.strictHenselization := hS.kummerNormalization_le (derivParamLogCoeff_mem_osharp hX hi)
    have e : Statement.derivParamLogResidue S Y i = S.frame.valuePow (-γ) * Statement.derivParamLogResidue S X i := by
      show S.residueEval (Statement.derivParamLogCoeff S (S.liftedMonomial (-γ) • X) i) = _
      rw [derivParamLogCoeff_smul, residueEval_xpow_mul hS hX (neg_mem hγ) haO]; rfl
    rw [e]; exact R.sub_mem (hupR (habar i hi)) (hell i)
  have hL0 : ∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → Statement.derivParamResidue S Y l = 0 := fun l hl => by
    have heO : Statement.derivParam S X l ∈ S.strictHenselization := hS.kummerNormalization_le (hX.1 _ (hS.regularParams_mem l))
    show S.residueEval (Statement.derivParam S (S.liftedMonomial (-γ) • X) l) = 0
    rw [derivParam_smul, residueEval_xpow_mul hS hX (neg_mem hγ) heO]
    have := hT l hl; unfold Statement.derivParamResidue at this; rw [this, mul_zero]
  have hBR : ∀ l l', s * Bco l l' ∈ R := by
    intro l l'
    obtain ⟨-, -, -, -, -, -, -, h8⟩ := hE
    have hBF := h8 l l'
    have e : s * Bco l l' = S.residueEvalInv (S.frame.valuePow (-γ) * S.residueEval (Bco l l')) := by
      rw [← residueEval_xpow_mul hS hX (neg_mem hγ) hBF.1, GradedData.up_ev hS hL1 (GradedData.mul_mem_liftFieldAlgClosure hS hL1 (xpowLift_mem_and_ev hS hL1 (neg_mem hγ)).1 hBF)]
    rw [e]; exact hupR (hBco l l')
  have hCl : ∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → S.liftedMonomial (-(Mv l)) * S.residueEvalInv (Statement.derivParamResidue S Y l) +
      (∑ l' : Fin S.dim, if S.numRoots ≤ (l' : ℕ) then S.liftedMonomial (Mv l' - Mv l) * (fun l l' => s * Bco l l') l l' *
        S.scaledParam Mv l' else 0) - S.residueEvalInv (Statement.monomialLogDerivative S Y (Mv l)) * S.scaledParam Mv l ∈ R := by
    intro l hl
    rw [hL0 l hl, GradedData.up_zero hS hL1, mul_zero, zero_add]
    refine R.sub_mem (sum_mem fun l' _ => ?_) (R.mul_mem (hell l) (DerivationFormula.omega_mem_R c Mv l))
    split_ifs with hl'
    · rw [hMv2 l hl, hMv2 l' hl', sub_self, xpowLift_zero hS hL1, one_mul]
      exact R.mul_mem (hBR l l') (DerivationFormula.omega_mem_R c Mv l')
    · exact R.zero_mem
  have hashY := TerminalCase.principalPart_mem_lam hS hL1 hDer h7S hD5 hc hMvG hMvL hfpY (fun l l' => s * Bco l l') θ hθ hθY
    hI hCl
  have hXN : S.liftedMonomial N ∈ R := hXR0 hNG hN
  have hYeq : Y = principalPart S Y (fun l l' => s * Bco l l') Mv + S.liftedMonomial N • V := by
    rw [← hYV]; abel
  have hY : Y ∈ logDerivations R (S.chartBoundary c Mv) := by
    rw [hYeq]; exact DerivationFormula.add_mem_logDerivations hashY (DerivationFormula.smul_mem_logDerivations hXN hV)
  refine ⟨⟨Y, hY, ?_⟩, ?_⟩
  · rw [hYdef, smul_smul, hsdef, ← xpowLift_add hS hL1 hγ (neg_mem hγ), add_neg_cancel, xpowLift_zero hS hL1, one_smul]
  · intro a ha hw1 hw0 hw2
    have haK : a ∈ algClosureInCompletion S.residueField := CodimOne.CurvesInputs.mem_Ka_of_mem_chart_topRing hS h7S hc ha
    have hup : S.residueEvalInv a ∈ R := hupR ha
    have hVa : V (S.residueEvalInv a) ∈ R := hV.1 _ hup
    have hsplit : S.liftedMonomial (-γ) * X (S.residueEvalInv a) = S.residueEvalInv (derivationToFun θ a) + S.liftedMonomial N * V (S.residueEvalInv a) := by
      have e1 : S.liftedMonomial (-γ) * X (S.residueEvalInv a) = Y (S.residueEvalInv a) := by rw [hYdef, Derivation.smul_apply, smul_eq_mul]
      rw [e1]
      conv_lhs => rw [hYeq]
      rw [Derivation.add_apply, Derivation.smul_apply, smul_eq_mul,
        TerminalCase.principalPart_up hS hL1 hDer h7S hD5 hc hMvG hMvL hfpY _ θ hθ hθY haK]
    have hwK : derivationToFun θ a ∈ algClosureInCompletion S.residueField := CodimOne.CurvesInputs.mem_Ka_of_mem_chart_topRing hS h7S hc hw1
    have hu1 : S.residueEvalInv (derivationToFun θ a) ∈ R := hupR hw1
    have hevu : S.residueEval (S.residueEvalInv (derivationToFun θ a)) = derivationToFun θ a := (GradedData.up_spec hS hL1 hwK).2
    have hnu : ‖derivationToFun θ a‖ = 1 := by
      have h1 := hOL hw1
      have h2 := hOL hw2
      rw [norm_inv] at h2
      have hpos : 0 < ‖derivationToFun θ a‖ := norm_pos_iff.2 hw0
      refine le_antisymm h1 ?_
      by_contra hlt
      push Not at hlt
      have : 1 < ‖derivationToFun θ a‖⁻¹ := (one_lt_inv₀ hpos).2 hlt
      linarith
    have ht2R : S.liftedMonomial N * V (S.residueEvalInv a) ∈ R := R.mul_mem hXN hVa
    have hevt2 : ‖S.residueEval (S.liftedMonomial N * V (S.residueEvalInv a))‖ < 1 := by
      rw [hS.residueEval_mul _ (hRsub _ hXN).1 _ (hRsub _ hVa).1, (xpowLift_mem_and_ev hS hL1 hNG).2, norm_mul]
      have hlt1 : ‖S.frame.valuePow N‖ < 1 := GradedData.norm_xpow_lt_one_of_pos hF hNG hNpos
      have hle1 : ‖S.residueEval (V (S.residueEvalInv a))‖ ≤ 1 := hOL (hRsub _ hVa).2
      calc _ ≤ ‖S.frame.valuePow N‖ * 1 := mul_le_mul_of_nonneg_left hle1 (norm_nonneg _)
        _ < 1 := by rw [mul_one]; exact hlt1
    have hy : S.liftedMonomial (-γ) * X (S.residueEvalInv a) ∈ R := by rw [hsplit]; exact R.add_mem hu1 ht2R
    have hevy : ‖S.residueEval (S.liftedMonomial (-γ) * X (S.residueEvalInv a))‖ = 1 := by
      rw [hsplit, hS.residueEval_add _ (hRsub _ hu1).1 _ (hRsub _ ht2R).1, hevu,
        IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hnu]; exact (ne_of_lt hevt2).symm), hnu]
      exact max_eq_left hevt2.le
    obtain ⟨hne0, hinv⟩ := EvalLiftAlgebra.inv_mem_R_of_not_norm_ev_lt_one hD5 hc hMvGL hy (by rw [hevy]; exact lt_irrefl 1)
    exact ⟨hy, hne0, hinv⟩

end Foliation.AllRanks.Local.LieAlgebroid
