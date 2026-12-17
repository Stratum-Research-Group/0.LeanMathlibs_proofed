import Foliation.AllRanks.Local.GradedData.ChartExpansionStatements
import Foliation.AllRanks.Local.GradedData.EvalLiftAlgebra
import Foliation.AllRanks.Local.GradedData.DerivationExpansionCoefficients
import Foliation.CodimOne.CurvesInputs.CurvesLemmasWhenSharpRingIsO
import Foliation.CodimOne.CurvesInputs.EvaluationOfLogDerivation
import Foliation.CodimOne.CurvesInputs.EvOnHenselizedChartRing
import Foliation.Curves.Local.Derivations.LocalTheoryComplete

universe u

namespace Foliation.AllRanks.Local.GradedData

open Curves.LocalToGlobal Curves.Local.Derivations Curves.Local.BoundedCase CoordinateDerivation Foliation.Statement GradedData
open CodimOne.CurvesInputs
open DerivationFormula

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

theorem half_mem_divisibleValueGroup {K : IntermediateField k Ω} {M : ℝ} (hM : M ∈ divisibleValueGroup K) : M / 2 ∈ divisibleValueGroup K := by
  have e : M / 2 = ((1 / 2 : ℚ) : ℚ) • M := by rw [Rat.smul_def]; push_cast; ring
  rw [e]; exact (divisibleValueGroup K).smul_mem _ hM

theorem norm_xpow_lt_one_of_pos {K : IntermediateField k Ω} {F : MonomialFrame K} (hF : F.IsMonomialFrame) {γ : ℝ}
    (hγ : γ ∈ divisibleValueGroup K) (h0 : 0 < γ) : ‖F.valuePow γ‖ < 1 := by
  have hv := hF.addValReal_valuePow γ hγ
  unfold addValReal at hv
  have hpos : 0 < ‖F.valuePow γ‖ := norm_pos_iff.2 (hF.valuePow_ne_zero γ hγ)
  exact (Real.log_neg_iff hpos).1 (by linarith)

theorem monomialExpansionFacts_chartRingsRegularHenselisation_chartDerivationLatticeBasis_of_toIsStandardRings {S : StrictHenselianSetting k Ω E} (hS : S.IsStandardRings) :
    MonomialExpansionFacts S.residueField S.frame ∧ ChartRingsRegularHenselisation S.residueField S.frame ∧ ChartDerivationLatticeBasis S.residueField S.frame := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h1, -, -, -, -, -, -, h7, -, -, -, -, -, h10, -⟩ :=
    allStatements_of_std S.residueField S.frame hS.frame_standard
  exact ⟨h1, h7, h10⟩

theorem coefficientFieldLifts_of_toIsStandardRings {S : StrictHenselianSetting k Ω E} (hS : S.IsStandardRings) : CoefficientFieldLifts S :=
  StrictHenselianSetting.coefficientFieldLifts_of_isHenselizationAt_of_isStdRg hS regularSystemOfParametersAlgebraicIndependent (isHenselizationAt_Osh_adjoin_coefficientFieldAndParams hS)

theorem towerChartRing_mem_of_toIsStandardRings {S : StrictHenselianSetting k Ω E} (hS : S.IsStandardRings) (h1C : MonomialExpansionFacts S.residueField S.frame) (h7 : ChartRingsRegularHenselisation S.residueField S.frame)
    (h10 : ChartDerivationLatticeBasis S.residueField S.frame) (c : TowerChart S.frame S.extendedTower) (hc : c.IsTowerChart) (M : Fin S.dim → ℝ)
    (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField ∧ M i ∈ c.lattice) :
    (∀ x ∈ S.chartScaledHenselization c M, x ∈ S.strictHenselization ∧ S.residueEval x ∈ c.stageRing S.extendedTower.numBlocks) ∧
      (∀ a ∈ c.stageRing S.extendedTower.numBlocks, ∃ x ∈ S.chartScaledHenselization c M, S.residueEval x = a) ∧
      ∀ x : S.chartScaledHenselization c M, S.residueEval (x : E) = 0 ↔ x ∈ S.scaledParamIdeal (S.chartScaledHenselization c M) M := by
  have h1 := coefficientFieldLifts_of_toIsStandardRings hS
  have hL2 := valuationRingPreimageHenselian_of_isStandardRings hS
  have hD5 := chartScaledHenselizationIsRegular_of_coefficientFieldLifts_of_chartDerivationLatticeBasis hS h1 h1C h7 h10
  refine ⟨fun x hx => ⟨CodimOne.CurvesInputs.R_le_Osh hS hL2 hD5 hc hM hx,
    ev_mem_chart_R_of_mem_R h1 hS hL2 hD5 h7 hc hM ⟨x, hx⟩⟩, fun a ha => ?_, fun x => ?_⟩
  · refine ⟨S.residueEvalInv a, CodimOne.CurvesInputs.up_mem_R h1 hS h7 hc M ha, ?_⟩
    exact (StrictHenselianSetting.up_mem_liftFieldAlgClosure_and_ev_up_of_coefficientFieldLifts_ringPart h1 (mem_Ka_of_mem_chart_topRing hS h7 hc ha)).2
  · constructor
    · exact mem_scaledParamIdeal_of_mem_R_of_ev_eq_zero h1 hS hL2 hD5 h7 hc hM x
    · intro hx
      exact StrictHenselianSetting.ev_eq_zero_of_mem_scaledParamIdeal_of_isStdRg hS (fun i => (hM i).1)
        (fun y hy => CodimOne.CurvesInputs.R_le_Osh hS hL2 hD5 hc hM hy) hx

theorem xpow_add_mem_chartRing {S : StrictHenselianSetting k Ω E} (hS : S.IsStandardRings) (c : TowerChart S.frame S.extendedTower) {a b : ℝ}
    (ha : a ∈ divisibleValueGroup S.residueField) (hb : b ∈ divisibleValueGroup S.residueField) (hA : S.frame.valuePow a ∈ c.stageRing 0) (hB : S.frame.valuePow b ∈ c.stageRing 0) :
    S.frame.valuePow (a + b) ∈ c.stageRing 0 := by
  rw [(frame_isMonomialFrame hS).valuePow_add a ha b hb]; exact (c.stageRing 0).mul_mem hA hB

theorem logDerivationExpansion_of_isGradedStandard_of_generalExponents (hP1 : ChartExpansionGeneralExponents (k := k) (Ω := Ω) (E := E)) : GoodScalingNonzeroConstantTerm (k := k) (Ω := Ω) (E := E) := by
  intro S hSG X hX fpc aij Bco eli elll hE C M0 Cq c M hEne hCh hEmu hMpos hlt hxpos
  have hS : S.IsStandardRings := hSG.toIsStandardRings
  obtain ⟨hC1, h7S, h10S⟩ := monomialExpansionFacts_chartRingsRegularHenselisation_chartDerivationLatticeBasis_of_toIsStandardRings hS
  have hL1 := coefficientFieldLifts_of_toIsStandardRings hS
  have hDer := dualDerivationsExist_of_coefficientFieldLifts S hS hL1
  have hfpO : ∀ p, derivCoordCoeff S X p ∈ S.strictHenselization := fun p => hS.kummerNormalization_le (derivCoordCoeff_mem_Osharp hS hX.1 p)
  have hP1' := by
    obtain ⟨hc, hCq, -, -, -, -, -, hMG, -, -, -, -, -, -, hEpCT, hxM2, -, -, -⟩ := id hCh
    have hM2G : M / 2 ∈ divisibleValueGroup S.residueField := half_mem_divisibleValueGroup hMG
    have hCTG : S.centreBound Cq c.dataPairs ∈ divisibleValueGroup S.residueField := ChartDerivationExponent.CT_mem_divisibleValueGroup hCq hc
    have hMM : S.frame.valuePow (M / 2 + M / 2) ∈ c.stageRing 0 := xpow_add_mem_chartRing hS c hM2G hM2G hxM2 hxM2
    have hMMM : S.frame.valuePow (M / 2 + M / 2 + M / 2) ∈ c.stageRing 0 :=
      xpow_add_mem_chartRing hS c (add_mem hM2G hM2G) hM2G hMM hxM2
    have hMC : S.frame.valuePow (M / 2 + S.centreBound Cq c.dataPairs) ∈ c.stageRing 0 := xpow_add_mem_chartRing hS c hM2G hCTG hxM2 hEpCT
    refine hP1 S hSG X ⟨1, S.strictHenselization.one_mem, X, hX, (one_smul E X).symm⟩ fpc aij Bco eli elll hE C M0 Cq c M
      (fun i => if (i : ℕ) < S.numRoots then 2 * M else M) (fun i hi => by simp [hi]) hCh ?_ ?_ ?_
    · intro i
      by_cases hi : (i : ℕ) < S.numRoots
      · simp only [if_pos hi]; rw [show 2 * M - M / 2 = M / 2 + M / 2 + M / 2 by ring]; exact hMMM
      · simp only [if_neg hi]; rw [show M - M / 2 = M / 2 by ring]; exact hxM2
    · intro l hl
      simp only [if_neg (not_lt.2 hl)]
      rw [show 3 * M / 2 - M + S.centreBound Cq c.dataPairs = M / 2 + S.centreBound Cq c.dataPairs by ring]; exact hMC
    · intro l l' l'' hl hl' hl''
      simp only [if_neg (not_lt.2 hl), if_neg (not_lt.2 hl'), if_neg (not_lt.2 hl'')]
      rw [show M + M - M - M / 2 + S.centreBound Cq c.dataPairs = M / 2 + S.centreBound Cq c.dataPairs by ring]; exact hMC
  obtain ⟨V0, hV0, hXeq⟩ := hP1'
  obtain ⟨hc, hCq, hReq, hCG, -, -, -, hMG, -, -, -, hML, -, -, hEpCT, hxM2, hEpq, hMvR, hlist⟩ := hCh
  set Mv : Fin S.dim → ℝ := fun i => if (i : ℕ) < S.numRoots then 2 * M else M with hMvdef
  have hMvlt : ∀ i : Fin S.dim, (i : ℕ) < S.numRoots → Mv i = 2 * M := fun i hi => by simp [hMvdef, hi]
  have hMvge : ∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → Mv l = M := fun l hl => by simp [hMvdef, not_lt.2 hl]
  have hL5 := towerDerivationsBoundedOnCharts_of_chartDerivationLatticeBasis S hS h10S
  have hD5 := chartScaledHenselizationIsRegular_of_coefficientFieldLifts_of_chartDerivationLatticeBasis hS hL1 hC1 h7S h10S
  have hF := frame_isMonomialFrame hS
  have hlatG : ∀ γ ∈ c.lattice, γ ∈ divisibleValueGroup S.residueField := EvalLiftAlgebra.lat_le_divisibleValueGroup hc
  have hMvG : ∀ i, Mv i ∈ divisibleValueGroup S.residueField := fun i => hlatG _ (hMvR i).1
  have hMvL : ∀ i, Mv i ∈ c.lattice := fun i => (hMvR i).1
  have hMvGL : ∀ i, Mv i ∈ divisibleValueGroup S.residueField ∧ Mv i ∈ c.lattice := fun i => ⟨hMvG i, hMvL i⟩
  obtain ⟨hRsub, -, hker⟩ := towerChartRing_mem_of_toIsStandardRings hS hC1 h7S h10S c hc Mv hMvGL
  set CT := S.centreBound Cq c.dataPairs with hCTdef
  have hCTG : CT ∈ divisibleValueGroup S.residueField := ChartDerivationExponent.CT_mem_divisibleValueGroup hCq hc
  set R := S.chartScaledHenselization c Mv with hRdef

  obtain ⟨l0, hl0, hE0⟩ := hEne
  have hnuv : ∀ a : Ω, a ≠ 0 → addVal a = ((addValReal a : ℝ) : EReal) := fun a ha => by
    unfold addVal addValReal; rw [if_neg ha]
  obtain ⟨l1, hl1, hE1, heA1⟩ : ∃ l1 : Fin S.dim, S.numRoots ≤ (l1 : ℕ) ∧ derivParamResidue S X l1 ≠ 0 ∧
      minParamResidueValuation S X = addVal (derivParamResidue S X l1) := by
    haveI : Nonempty (Fin S.dim) := ⟨l0⟩
    obtain ⟨l1, hl1⟩ := exists_eq_ciInf_of_finite
      (f := fun l : Fin S.dim => if S.numRoots ≤ (l : ℕ) then addVal (derivParamResidue S X l) else (⊤ : EReal))
    have hle : minParamResidueValuation S X ≤ addVal (derivParamResidue S X l0) := by
      have := iInf_le (fun l : Fin S.dim => if S.numRoots ≤ (l : ℕ) then addVal (derivParamResidue S X l) else (⊤ : EReal)) l0
      simp only [if_pos hl0] at this
      exact this
    have hfin : addVal (derivParamResidue S X l0) ≠ ⊤ := by rw [hnuv _ hE0]; exact EReal.coe_ne_top _
    have he : minParamResidueValuation S X = if S.numRoots ≤ (l1 : ℕ) then addVal (derivParamResidue S X l1) else (⊤ : EReal) := hl1.symm
    by_cases h1 : S.numRoots ≤ (l1 : ℕ)
    · rw [if_pos h1] at he
      refine ⟨l1, h1, fun h0 => ?_, he⟩
      rw [he, h0] at hle
      have : addVal (0 : Ω) = ⊤ := by unfold addVal; simp
      rw [this, top_le_iff] at hle
      exact hfin hle
    · rw [if_neg h1] at he
      rw [he, top_le_iff] at hle
      exact absurd hle hfin
  set eA := (minParamResidueValuation S X).toReal with heAdef
  have heAv : eA = addValReal (derivParamResidue S X l1) := by
    rw [heAdef, heA1, hnuv _ hE1, EReal.toReal_coe]
  have heAL : eA ∈ c.lattice := by rw [heAv]; exact ((hEmu l1 hl1 hE1).1).2.1
  have heAG : eA ∈ divisibleValueGroup S.residueField := hlatG _ heAL
  have hMGL : M ∈ divisibleValueGroup S.residueField := hMG

  have hXR0 : ∀ {N' : ℝ}, N' ∈ divisibleValueGroup S.residueField → S.frame.valuePow N' ∈ c.stageRing 0 → S.liftedMonomial N' ∈ R := fun _ h0 =>
    DerivationFormula.chartRing_subset_R c Mv (up_mem_chartRing hS hL1 h7S hc (TowerChart.R_monotone c (Nat.zero_le _) h0))
  have hM2G : M / 2 ∈ divisibleValueGroup S.residueField := half_mem_divisibleValueGroup hMG
  have hDG : M - eA - C - CT ∈ divisibleValueGroup S.residueField := sub_mem (sub_mem (sub_mem hMG heAG) hCG) hCTG
  have hXD : S.liftedMonomial (M - eA - C - CT) ∈ R := hXR0 hDG hxpos
  have hXCT : S.liftedMonomial CT ∈ R := hXR0 hCTG hEpCT
  have hXM2 : S.liftedMonomial (M / 2) ∈ R := hXR0 hM2G hxM2

  have hmulR : ∀ y : E, S.liftedMonomial C * y ∈ R → S.liftedMonomial (M - eA) * y ∈ R := by
    intro y hy
    have e : S.liftedMonomial (M - eA) = S.liftedMonomial (M - eA - C - CT) * S.liftedMonomial CT * S.liftedMonomial C := by
      rw [← xpowLift_add hS hL1 hDG hCTG, ← xpowLift_add hS hL1 (add_mem hDG hCTG) hCG]; congr 1; ring
    rw [e, mul_assoc]
    exact R.mul_mem (R.mul_mem hXD hXCT) hy
  have hωR : ∀ j, S.scaledParam Mv j ∈ R := fun j => DerivationFormula.omega_mem_R c Mv j
  have hratR : ∀ q : ℚ, (q : E) ∈ R := fun q => by
    rw [← map_ratCast (algebraMap k E) q]; exact R.algebraMap_mem _
  have hupfp : ∀ p, S.liftedMonomial C * S.residueEvalInv (S.residueEval (derivCoordCoeff S X p)) ∈ R := fun p => hlist _ (Or.inl ⟨p, rfl⟩)
  have hell : ∀ i, S.liftedMonomial (M - eA) * S.residueEvalInv (monomialLogDerivative S X (Mv i)) ∈ R := by
    intro i
    rw [up_monomialLogDerivative hS hL1 hDer hMvG X hfpO i, Finset.mul_sum]
    refine sum_mem fun p _ => ?_
    rw [← mul_assoc]
    exact R.mul_mem (hmulR _ (hupfp p)) (hratR _)

  have hElK : ∀ l, derivParamResidue S X l ∈ algClosureInCompletion S.residueField := by
    intro l
    exact ev_mem_Ka hS (hS.kummerNormalization_le (hX.1 _ (hS.regularParams_mem l)))
  have hEl : ∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → S.liftedMonomial (-eA) * S.residueEvalInv (derivParamResidue S X l) ∈ R := by
    intro l hl
    by_cases h0 : derivParamResidue S X l = 0
    · rw [h0, up_zero hS hL1, mul_zero]; exact R.zero_mem
    · obtain ⟨⟨-, γL, hg, -, -⟩, hxg⟩ := hEmu l hl h0
      have hγG := hlatG _ γL
      have hgK : S.frame.valuePow (-addValReal (derivParamResidue S X l)) * derivParamResidue S X l ∈ algClosureInCompletion S.residueField :=
        (algClosureInCompletion S.residueField).mul_mem (hF.valuePow_mem _ (neg_mem hγG)) (hElK l)
      have hE' : derivParamResidue S X l = S.frame.valuePow (addValReal (derivParamResidue S X l)) * (S.frame.valuePow (-addValReal (derivParamResidue S X l)) * derivParamResidue S X l) := by
        rw [← mul_assoc, ← hF.valuePow_add _ hγG _ (neg_mem hγG), add_neg_cancel, Curves.Local.Derivations.xpow_zero hF, one_mul]
      have e : S.liftedMonomial (-eA) * S.residueEvalInv (derivParamResidue S X l) =
          S.liftedMonomial (addValReal (derivParamResidue S X l) - eA) * S.residueEvalInv (S.frame.valuePow (-addValReal (derivParamResidue S X l)) * derivParamResidue S X l) := by
        conv_lhs => rw [hE']
        rw [up_mul hS hL1 (hF.valuePow_mem _ hγG) hgK, show S.residueEvalInv (S.frame.valuePow (addValReal (derivParamResidue S X l))) = S.liftedMonomial (addValReal (derivParamResidue S X l))
          from rfl, ← mul_assoc, ← xpowLift_add hS hL1 (neg_mem heAG) hγG]
        congr 2; ring
      rw [e]
      exact R.mul_mem (hXR0 (sub_mem hγG heAG) hxg) (DerivationFormula.chartRing_subset_R c Mv (up_mem_chartRing hS hL1 h7S hc hg))

  obtain ⟨-, -, hL5c⟩ := (hL5 Cq hCq).2 c hc
  have hθ := hL5c hReq hEpCT (fun p => hEpq p)
  choose θ hθL hθv using hθ
  have hXfull : X = principalPart S X Bco Mv + S.liftedMonomial (M / 2 - C - CT) • V0 := by
    rw [← hXeq]; abel
  have hNG : M / 2 - C - CT ∈ divisibleValueGroup S.residueField := sub_mem (sub_mem hM2G hCG) hCTG
  have hrem : S.liftedMonomial (M - eA) * S.liftedMonomial (M / 2 - C - CT) ∈ R := by
    rw [← xpowLift_add hS hL1 (sub_mem hMG heAG) hNG,
      show M - eA + (M / 2 - C - CT) = (M - eA - C - CT) + M / 2 by ring, xpowLift_add hS hL1 hDG hM2G]
    exact R.mul_mem hXD hXM2
  have hW : S.liftedMonomial (M - eA) • X ∈ S.chartLogDerivations c Mv := by
    rw [hXfull, smul_add, smul_smul]
    refine DerivationFormula.add_mem_logDerivations ?_ (DerivationFormula.smul_mem_logDerivations hrem hV0)
    unfold principalPart
    rw [smul_add, smul_add, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
    refine DerivationFormula.add_mem_logDerivations (DerivationFormula.add_mem_logDerivations (DerivationFormula.sum_mem_logDerivations _ _ fun p _ => ?_) (DerivationFormula.sum_mem_logDerivations _ _ fun i _ => ?_)) (DerivationFormula.sum_mem_logDerivations _ _ fun l _ => ?_)
    · have e : S.liftedMonomial (M - eA) • (S.residueEvalInv (S.residueEval (derivCoordCoeff S X p)) • S.coordDerivationScaled Mv p) =
          (S.liftedMonomial (M - eA - C - CT) * (S.liftedMonomial C * S.residueEvalInv (S.residueEval (derivCoordCoeff S X p)))) • (S.liftedMonomial CT • S.coordDerivationScaled Mv p) := by
        rw [smul_smul, smul_smul]
        congr 1
        rw [show S.liftedMonomial (M - eA) = S.liftedMonomial (M - eA - C - CT) * S.liftedMonomial C * S.liftedMonomial CT by
          rw [← xpowLift_add hS hL1 hDG hCG, ← xpowLift_add hS hL1 (add_mem hDG hCG) hCTG]; congr 1; ring]
        ring
      rw [e]
      exact DerivationFormula.smul_mem_logDerivations (R.mul_mem hXD (hupfp p))
        (xpowLift_smul_coordDerivationScaled_mem_chartLogDerivations hS hL1 hDer h7S hD5 hc hMvG hMvL hCTG p (θ p) (hθL p) (hθv p))
    · split_ifs with hi
      · rw [smul_smul, show S.liftedMonomial (M - eA) * ((S.residueEvalInv (derivParamLogResidue S X i) - S.residueEvalInv (monomialLogDerivative S X (Mv i))) * S.scaledParam Mv i) =
          (S.liftedMonomial (M - eA) * S.residueEvalInv (derivParamLogResidue S X i) - S.liftedMonomial (M - eA) * S.residueEvalInv (monomialLogDerivative S X (Mv i))) * S.scaledParam Mv i by ring,
          ← smul_smul]
        exact DerivationFormula.smul_mem_logDerivations (R.sub_mem (hmulR _ (hlist _ (Or.inr (Or.inr (Or.inl ⟨i, hi, rfl⟩))))) (hell i))
          (omega_smul_scaledParamDerivation_mem_chartLogDerivations hS hL1 hDer h7S hD5 hc hMvG hMvL i hi)
      · rw [smul_zero]; exact DerivationFormula.zero_mem_logDerivations
    · split_ifs with hl
      · rw [smul_smul]
        refine DerivationFormula.smul_mem_logDerivations ?_ (scaledParamDerivation_mem_chartLogDerivations hS hL1 hDer h7S hD5 hc hMvG hMvL l hl)
        rw [mul_sub, mul_add, Finset.mul_sum]
        refine R.sub_mem (R.add_mem ?_ (sum_mem fun l' _ => ?_)) ?_
        · rw [← mul_assoc, ← xpowLift_add hS hL1 (sub_mem hMG heAG) (neg_mem (hMvG l)), hMvge l hl,
            show M - eA + -M = -eA by ring]
          exact hEl l hl
        · split_ifs with hl'
          · rw [hMvge l hl, hMvge l' hl', sub_self, xpowLift_zero hS hL1, one_mul, ← mul_assoc]
            exact R.mul_mem (hmulR _ (hlist _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, l', rfl⟩))))))))
              (hωR l')
          · rw [mul_zero]; exact R.zero_mem
        · rw [← mul_assoc]; exact R.mul_mem (hell l) (hωR l)
      · rw [smul_zero]; exact DerivationFormula.zero_mem_logDerivations
  refine ⟨sub_mem heAL hML, ⟨S.liftedMonomial (M - eA) • X, hW, ?_⟩, ?_⟩
  · rw [smul_smul, ← xpowLift_add hS hL1 (sub_mem heAG hMG) (sub_mem hMG heAG), show eA - M + (M - eA) = 0 by ring,
      xpowLift_zero hS hL1, one_smul]
  · intro l hl hne hv
    have hy : S.liftedMonomial (M - eA) * X (S.scaledParam Mv l) ∈ R := by
      have := hW.1 _ (hωR l); rwa [Derivation.smul_apply, smul_eq_mul] at this

    have hXw : X (S.scaledParam Mv l) = leadingOmegaCoeffOfDerivation S X Bco Mv l + S.liftedMonomial (M / 2 - C - CT) * V0 (S.scaledParam Mv l) := by
      have h := congrArg (fun D : Derivation k E E => D (S.scaledParam Mv l)) hXfull
      simp only [Derivation.add_apply, Derivation.smul_apply, smul_eq_mul] at h
      rw [h, principalPart_eq, Derivation.add_apply, Curves.Local.Derivations.derivation_finset_sum_apply, Curves.Local.Derivations.derivation_finset_sum_apply]
      simp only [Derivation.smul_apply, smul_eq_mul]
      have h1 : ∑ p, S.residueEvalInv (S.residueEval (derivCoordCoeff S X p)) * S.coordDerivationScaled Mv p (S.scaledParam Mv l) = 0 :=
        Finset.sum_eq_zero fun p _ => by rw [(coordDerivationScaled_spec hS hL1 hDer hMvG p).2 l, mul_zero]
      have h2 : ∑ i, leadingOmegaCoeffOfDerivation S X Bco Mv i * S.scaledParamDerivation Mv i (S.scaledParam Mv l) = leadingOmegaCoeffOfDerivation S X Bco Mv l := by
        rw [Finset.sum_eq_single l]
        · rw [(scaledParamDerivation_spec hS hL1 hDer hMvG l).2 l, if_pos rfl, mul_one]
        · intro i _ hi; rw [(scaledParamDerivation_spec hS hL1 hDer hMvG i).2 l, if_neg hi, mul_zero]
        · simp
      rw [h1, h2, zero_add]

    obtain ⟨⟨-, -, hg, hg', -⟩, -⟩ := hEmu l hl hne
    rw [hv] at hg hg'
    have hgK : S.frame.valuePow (-eA) * derivParamResidue S X l ∈ algClosureInCompletion S.residueField :=
      (algClosureInCompletion S.residueField).mul_mem (hF.valuePow_mem _ (neg_mem heAG)) (hElK l)
    set u := S.residueEvalInv (S.frame.valuePow (-eA) * derivParamResidue S X l) with hudef
    have hu_eq : S.liftedMonomial (M - eA) * S.liftedMonomial (-Mv l) * S.residueEvalInv (derivParamResidue S X l) = u := by
      rw [← xpowLift_add hS hL1 (sub_mem hMG heAG) (neg_mem (hMvG l)), hMvge l hl, show M - eA + -M = -eA by ring,
        hudef, up_mul hS hL1 (hF.valuePow_mem _ (neg_mem heAG)) (hElK l)]
      rfl
    have huR : u ∈ R := DerivationFormula.chartRing_subset_R c Mv (up_mem_chartRing hS hL1 h7S hc hg)
    have hevu : S.residueEval u = S.frame.valuePow (-eA) * derivParamResidue S X l := (up_spec hS hL1 hgK).2
    have hOL : ∀ {a : Ω}, a ∈ c.stageRing S.extendedTower.numBlocks → ‖a‖ ≤ 1 := fun ha =>
      (((h7S S.extendedTower (tower_isTower hS) c hc).2 S.extendedTower.numBlocks le_rfl).1 ha).2
    have hnu : ‖S.residueEval u‖ = 1 := by
      rw [hevu]
      have h1 := hOL hg
      have h2 := hOL hg'
      have hprod : (S.frame.valuePow (-eA) * derivParamResidue S X l) * (S.frame.valuePow eA * (derivParamResidue S X l)⁻¹) = 1 := by
        have e0 := hF.valuePow_add (-eA) (neg_mem heAG) eA heAG
        rw [neg_add_cancel, Curves.Local.Derivations.xpow_zero hF] at e0
        calc _ = (S.frame.valuePow (-eA) * S.frame.valuePow eA) * (derivParamResidue S X l * (derivParamResidue S X l)⁻¹) := by ring
          _ = 1 := by rw [← e0, mul_inv_cancel₀ hne, one_mul]
      have hn := congrArg norm hprod
      rw [norm_mul, norm_one] at hn
      have h0 := norm_nonneg (S.frame.valuePow (-eA) * derivParamResidue S X l)
      have h0' := norm_nonneg (S.frame.valuePow eA * (derivParamResidue S X l)⁻¹)
      refine le_antisymm h1 ?_
      nlinarith
    have hevω : ∀ j, S.residueEval (S.scaledParam Mv j) = 0 := fun j =>
      (hker ⟨_, hωR j⟩).2 (Ideal.subset_span ⟨j, rfl⟩)
    have hgω : ∀ g ∈ R, ∀ j, S.residueEval (g * S.scaledParam Mv j) = 0 := fun g hg j => by
      rw [hS.residueEval_mul g (hRsub g hg).1 _ (hRsub _ (hωR j)).1, hevω j, mul_zero]
    set gB : Fin S.dim → E := fun l' => if S.numRoots ≤ (l' : ℕ) then S.liftedMonomial (M - eA) * S.liftedMonomial (Mv l' - Mv l) * Bco l l'
      else 0 with hgB
    have hgBR : ∀ l', gB l' ∈ R := by
      intro l'; simp only [hgB]; split_ifs with hl'
      · rw [hMvge l hl, hMvge l' hl', sub_self, xpowLift_zero hS hL1, mul_one]
        exact hmulR _ (hlist _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨l, l', rfl⟩)))))))
      · exact R.zero_mem
    set gE := S.liftedMonomial (M - eA) * S.residueEvalInv (monomialLogDerivative S X (Mv l)) with hgE
    set t1 := (∑ l', gB l' * S.scaledParam Mv l') - gE * S.scaledParam Mv l with ht1
    set V0w := V0 (S.scaledParam Mv l) with hV0w
    have hV0wR : V0w ∈ R := hV0.1 _ (hωR l)
    have hNp : M - eA + (M / 2 - C - CT) ∈ divisibleValueGroup S.residueField := add_mem (sub_mem hMG heAG) hNG
    set t2 := S.liftedMonomial (M - eA + (M / 2 - C - CT)) * V0w with ht2
    have hsum : ∑ l', gB l' * S.scaledParam Mv l' = S.liftedMonomial (M - eA) * ∑ l' : Fin S.dim,
        (if S.numRoots ≤ (l' : ℕ) then S.liftedMonomial (Mv l' - Mv l) * Bco l l' * S.scaledParam Mv l' else 0) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l' _ => ?_; simp only [hgB]; split_ifs <;> ring
    have hsplit : S.liftedMonomial (M - eA) * X (S.scaledParam Mv l) = u + t1 + t2 := by
      rw [hXw, ← hu_eq, ht1, ht2, xpowLift_add hS hL1 (sub_mem hMG heAG) hNG, hsum, hgE]
      unfold leadingOmegaCoeffOfDerivation
      rw [if_neg (not_lt.2 hl)]
      ring
    have ht1R : t1 ∈ R :=
      R.sub_mem (sum_mem fun l' _ => R.mul_mem (hgBR l') (hωR l')) (R.mul_mem (hell l) (hωR l))
    have hevt1 : S.residueEval t1 = 0 := by
      rw [ht1, ev_sub hS (hRsub _ (sum_mem fun l' _ => R.mul_mem (hgBR l') (hωR l'))).1
          (hRsub _ (R.mul_mem (hell l) (hωR l))).1,
        ev_sum hS _ _ (fun l' _ => (hRsub _ (R.mul_mem (hgBR l') (hωR l'))).1), hgω _ (hell l) l,
        Finset.sum_eq_zero (fun l' _ => hgω _ (hgBR l') l'), sub_zero]
    have hXN : S.liftedMonomial (M - eA + (M / 2 - C - CT)) ∈ R := by
      rw [xpowLift_add hS hL1 (sub_mem hMG heAG) hNG]; exact hrem
    have ht2R : t2 ∈ R := R.mul_mem hXN hV0wR
    have hevt2 : ‖S.residueEval t2‖ < 1 := by
      rw [ht2, hS.residueEval_mul _ (hRsub _ hXN).1 _ (hRsub _ hV0wR).1, (xpowLift_mem_and_ev hS hL1 hNp).2, norm_mul]
      have hlt1 : ‖S.frame.valuePow (M - eA + (M / 2 - C - CT))‖ < 1 := norm_xpow_lt_one_of_pos hF hNp (by linarith)
      have hle1 : ‖S.residueEval V0w‖ ≤ 1 := hOL (hRsub _ hV0wR).2
      calc _ ≤ ‖S.frame.valuePow (M - eA + (M / 2 - C - CT))‖ * 1 := mul_le_mul_of_nonneg_left hle1 (norm_nonneg _)
        _ < 1 := by rw [mul_one]; exact hlt1
    have hevy : ‖S.residueEval (S.liftedMonomial (M - eA) * X (S.scaledParam Mv l))‖ = 1 := by
      rw [hsplit, hS.residueEval_add _ (hRsub _ (R.add_mem huR ht1R)).1 _ (hRsub _ ht2R).1,
        hS.residueEval_add _ (hRsub _ huR).1 _ (hRsub _ ht1R).1, hevt1, add_zero,
        IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hnu]; exact (ne_of_lt hevt2).symm), hnu]
      exact max_eq_left hevt2.le
    obtain ⟨hne0, hinv⟩ := EvalLiftAlgebra.inv_mem_R_of_not_norm_ev_lt_one hD5 hc hMvGL hy (by rw [hevy]; exact lt_irrefl 1)
    exact ⟨hy, hne0, hinv⟩

end Foliation.AllRanks.Local.GradedData

namespace Foliation.AllRanks.Local.GradedData

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

theorem gradedLogDerivationExpansion_of_generalExponents (hP1 : ChartExpansionGeneralExponents (k := k) (Ω := Ω) (E := E)) : GoodScalingNonzeroConstantTerm (k := k) (Ω := Ω) (E := E) :=
  logDerivationExpansion_of_isGradedStandard_of_generalExponents hP1

end Foliation.AllRanks.Local.GradedData
