import Foliation.AllRanks.Local.LieAlgebroid.NotTangentCase

universe u

namespace Foliation.AllRanks.Local.LieAlgebroid

set_option linter.style.haveILetI false

open Curves.Local.Derivations Curves.Local.ThickTowers Curves.Local.BoundedCase Curves.LocalToGlobal StrictHenselianSetting RuleLists TowerCharts Foliation.Statement RationalCharts
open GradedData

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {S : StrictHenselianSetting k Ω E}

theorem lowerTowerField_le_residueField (hS : S.IsStandardRings) (j : ℕ) : S.lowerTowerField j ≤ S.residueField := by
  refine IntermediateField.adjoin_le_iff.2 ?_
  rintro v ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨q, -, rfl⟩)
  · exact hS.frame_standard.2.valueCoord_mem i
  · exact hS.frame_standard.2.residueCoord_mem i
  · exact (yy_mem_ne_zero hS.extendedTower_spec q).1

theorem mem_residueFieldAlgClosure_of_isAlgebraic_lowerTowerField (hS : S.IsStandardRings) {j : ℕ} {a : Ω} (ha : IsAlgebraic (S.lowerTowerField j) a) : a ∈ algClosureInCompletion S.residueField :=
  relAlgClosure_mono (lowerTowerField_le_residueField hS j) ((mem_relAlgClosure_iff _ a).2 ha.isIntegral)

theorem conj_mem_residueFieldAlgClosure (hS : S.IsStandardRings) {j : ℕ} {a b : Ω} (ha : IsAlgebraic (S.lowerTowerField j) a)
    (hb : b ∈ conjugates (S.lowerTowerField j) a) : b ∈ algClosureInCompletion S.residueField := by
  letI : Algebra (S.lowerTowerField j) Ω := (S.lowerTowerField j).toAlgebra
  letI : Module.IsTorsionFree (S.lowerTowerField j) Ω := DivisionSemiring.to_moduleIsTorsionFree
  have hint := ha.isIntegral
  have hb' : Polynomial.aeval b (minpoly (S.lowerTowerField j) a) = 0 := (Polynomial.mem_rootSet.1 hb).2
  have : IsIntegral (S.lowerTowerField j) b := ⟨minpoly (S.lowerTowerField j) a, minpoly.monic hint, by rwa [Polynomial.aeval_def] at hb'⟩
  exact relAlgClosure_mono (lowerTowerField_le_residueField hS j) ((mem_relAlgClosure_iff _ b).2 this)

theorem isSlicingWitness_of_towerCoordinate {n ρ : ℕ} {D : UniformizationData k Ω E} (hV : D.IsValid n ρ) (hSG : IsGradedStandard S) (hC : SameTowerData S D)
    (L : TowerChartList S) (hL : L.IsValid) (Cq : Ω → ℝ) (hCq : S.IsCentreBoundAdmissible Cq) (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ)
    (hMΓ : ∀ i, M i ∈ divisibleValueGroup S.residueField) (hR : MeetsTowerChartRules S L Cq c M)
    (eps : S.chartScaledHenselization c M →ₐ[k] Ω) (mp : ℕ) (qx : Fin S.frame.valueRank → Fin S.frame.valueRank → ℤ) (nexp : Fin D.numBoundary → Fin S.frame.valueRank → ℤ)
    (rh : Fin (Fintype.card (TowerCoordIdx S)) → Fin S.frame.valueRank → ℤ) (je : Fin (Fintype.card (TowerCoordIdx S)) → ℕ)
    (e : (p : Fin (Fintype.card (TowerCoordIdx S))) → Fin (je p) → E)
    (P : (p : Fin (Fintype.card (TowerCoordIdx S))) → Polynomial (Algebra.adjoin k (Set.range (e p))))
    (heps : ∀ z, eps z = S.residueEval (z : E)) (hrat : (towerChartOfRationalType S D c M eps mp qx nexp rh je e P).IsOfRationalType)
    (hRU : RootsAreUpConjugates S c je e P)
    (X : Derivation k E E) (al : Fin D.numBoundary → ℤ) (hXh : Slicing.IsHomogeneousDerivation D al X) (hXt : Slicing.IsFoliationLogDerivation D X)
    (γ : ℝ) (hγ : γ ∈ c.lattice) (hlam : MemMonomialMulLogDerivations (S.chartScaledHenselization c M) (S.chartBoundary c M) (S.liftedMonomial γ) X)
    (p : S.extendedTower.Index) (hup : c.normalizedCoord p ∈ c.stageRing S.extendedTower.numBlocks) (hu0 : c.normalizedCoord p ≠ 0)
    (hcen : c.center p ≠ 0 → ∀ a' ∈ conjugates (S.lowerTowerField p.1.val) (c.center p), a' ≠ c.center p → addValReal (c.center p - a') ≤ c.radius p)
    (hu : IsUnitInSubalgebra (S.chartScaledHenselization c M) (S.liftedMonomial (-γ) * X (S.residueEvalInv (c.normalizedCoord p)))) :
    ∃ (C : RationalChart D) (cg : Fin C.r → ℤ) (p0 : Fin C.c), IsSlicingWitness D C X al cg p0 := by
  classical
  have hS := hSG.toIsStandardRings
  have h1 : CoefficientFieldLifts S := RuleLists.coefficientFieldLifts_of_toIsStandardRings hS
  obtain ⟨-, h7, -⟩ := monomialExpansionFacts_chartRingsRegularHenselisation_chartDerivationLatticeBasis_of_toIsStandardRings hS
  have hF : S.frame.IsMonomialFrame := hS.frame_standard.2
  have hc : c.IsTowerChart := hR.1
  have hγΓ : γ ∈ divisibleValueGroup S.residueField := BaseChart.lat_le_divisibleValueGroup hc.isBaseChart hγ
  have homR : ∀ i : Fin S.dim, S.scaledParam M i ∈ S.chartScaledHenselization c M := fun i => omega_mem_henselRing c M i
  let C := towerChartOfRationalType S D c M eps mp qx nexp rh je e P
  have hgam : ∀ i : Fin C.r, c.exponent i ∈ divisibleValueGroup S.residueField := fun i =>
    BaseChart.lat_le_divisibleValueGroup hc.isBaseChart (AddSubgroup.subset_closure ⟨i, rfl⟩)
  have hxp : ∀ j : Fin C.r, ((C.monomialParam j : C.R) : E) = S.liftedMonomial (c.exponent j) := fun j => by
    show ((toSubalgebraOrZero (S.chartScaledHenselization c M) (S.chartMonomialCoord c j) : S.chartScaledHenselization c M) : E) = _
    unfold toSubalgebraOrZero; rw [dif_pos (CodimOne.CurvesInputs.chartMonomialCoord_mem_R h1 hS h7 hc M j)]; rfl

  have hmonb : ∀ b : Fin C.r → ℤ, C.laurentMonomial b = S.liftedMonomial (∑ j, b j • c.exponent j) := by
    intro b
    show ∏ j, ((C.monomialParam j : C.R) : E) ^ b j = _
    rw [setting_xpow_sum_eq_prod h1 hS _ _ (fun i => zsmul_mem (hgam i) _)]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [hxp j, X_zsmul_of_coefficientFieldLifts_of_isStdRg h1 hS (hgam j)]
  have hlatj : ∀ j : Fin C.r, C.valuationXPrime j = c.exponent j := by
    intro j
    have e0 : C.valuationXPrime j = addValReal (S.residueEval ((C.monomialParam j : C.R) : E)) := congrArg addValReal (heps (C.monomialParam j))
    rw [e0, hxp j, (ExpansionFormula.xpow_mem_liftFieldAlgClosure_and_eval_xpow hS h1 (hgam j)).2, hF.addValReal_valuePow _ (hgam j)]
  have hlatV : ∀ b : Fin C.r → ℤ, Slicing.monomialValue C b = ∑ j, b j • c.exponent j := by
    intro b
    show ∑ j, (b j : ℝ) * C.valuationXPrime j = _
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hlatj j, zsmul_eq_mul]
  have hsumΓ : ∀ b : Fin C.r → ℤ, (∑ j, b j • c.exponent j) ∈ divisibleValueGroup S.residueField := fun b =>
    sum_mem fun j _ => zsmul_mem (hgam j) _
  obtain ⟨cg, hcg⟩ : ∃ cg : Fin C.r → ℤ, γ = ∑ i, cg i • c.exponent i :=
    (AddSubgroup.mem_closure_range_iff_of_fintype).1 hγ
  have hmon : C.laurentMonomial (-cg) = S.liftedMonomial (-γ) := by
    rw [hmonb, hcg, ← Finset.sum_neg_distrib]
    refine congrArg S.liftedMonomial (Finset.sum_congr rfl fun j _ => ?_)
    rw [Pi.neg_apply, neg_smul]
  have hXX : S.liftedMonomial (-γ) * S.liftedMonomial γ = 1 := by
    rw [X_neg_of_coefficientFieldLifts_of_isStdRg h1 hS hγΓ, inv_mul_cancel₀ (X_ne_zero_of_coefficientFieldLifts_of_isStdRg h1 hS hγΓ)]

  let p0 : Fin C.c := Fintype.equivFin (TowerCoordIdx S) (Sum.inl p)
  have hp0 : towerCoordIdxOfFin S p0 = Sum.inl p := by simp [towerCoordIdxOfFin, p0]
  have hupR : S.residueEvalInv (c.normalizedCoord p) ∈ S.chartScaledHenselization c M := CodimOne.CurvesInputs.up_mem_R h1 hS h7 hc M hup
  have hu0' : ((C.u p0 : C.R) : E) = S.residueEvalInv (c.normalizedCoord p) := by
    show ((toSubalgebraOrZero (S.chartScaledHenselization c M) (towerCoordU S c M (towerCoordIdxOfFin S p0)) : S.chartScaledHenselization c M) : E) = _
    rw [hp0]
    show ((toSubalgebraOrZero (S.chartScaledHenselization c M) (S.residueEvalInv (c.normalizedCoord p)) : S.chartScaledHenselization c M) : E) = _
    unfold toSubalgebraOrZero; rw [dif_pos hupR]
  have ha0 : C.center p0 = S.residueEvalInv (c.center p) := by
    show towerCoordCentre S c (towerCoordIdxOfFin S p0) = _
    rw [hp0]; rfl
  have hy0 : C.y p0 = S.towerCoordLift p := by
    show towerCoordY S (towerCoordIdxOfFin S p0) = _
    rw [hp0]; rfl

  have haK : c.center p ∈ algClosureInCompletion S.residueField := mem_residueFieldAlgClosure_of_isAlgebraic_lowerTowerField hS (chart_centre_isAlgebraic hS hc p)
  have hρΓ : c.radius p ∈ divisibleValueGroup S.residueField := BaseChart.lat_le_divisibleValueGroup hc.isBaseChart (hc.radius_mem_lattice p)
  have hyK : S.extendedTower.elemAt p ∈ algClosureInCompletion S.residueField := Curves.Local.Derivations.le_relAlgClosure _ (yy_mem_ne_zero hS.extendedTower_spec p).1
  have huK : c.normalizedCoord p ∈ algClosureInCompletion S.residueField := by
    show (S.extendedTower.elemAt p - c.center p) / S.frame.valuePow (c.radius p) ∈ algClosureInCompletion S.residueField
    exact div_mem (sub_mem hyK haK) (hF.valuePow_mem _ hρΓ)

  have hly : S.towerCoordLift p = S.residueEvalInv (S.extendedTower.elemAt p) := by
    have hB := ExpansionFormula.residueCoordLift_mem_liftFieldAlgClosure hS h1 (CodimOne.CurvesInputs.dualDerivationsExist_of_coefficientFieldLifts S hS h1) (Sum.inr (Sum.inr p))
    have e1 := ExpansionFormula.lift_eval hS h1 hB
    rw [ExpansionFormula.eval_residueCoordLift hS] at e1
    exact e1.symm

  have hCh := hrat.1
  have hB := hrat.2.2.1
  have hrh : Slicing.monomialValue C (C.radiusExponent p0) = c.radius p := by
    rw [hlatV]
    have e1 := (hB p0).1
    rw [hu0', hy0, ha0, hmonb, hly] at e1
    have hyy : S.extendedTower.elemAt p - c.center p = c.normalizedCoord p * S.frame.valuePow (c.radius p) := by
      show _ = (S.extendedTower.elemAt p - c.center p) / S.frame.valuePow (c.radius p) * S.frame.valuePow (c.radius p)
      rw [div_mul_cancel₀ _ (hF.valuePow_ne_zero _ hρΓ)]
    rw [← ExpansionFormula.lift_sub hS h1 hyK haK, hyy, ExpansionFormula.lift_mul hS h1 huK (hF.valuePow_mem _ hρΓ)] at e1
    have e2 : S.liftedMonomial (∑ j, C.radiusExponent p0 j • c.exponent j) = S.liftedMonomial (c.radius p) :=
      mul_left_cancel₀ (ExpansionFormula.lift_ne_zero hS h1 huK hu0) e1
    have e3 : addValReal (S.residueEval (S.liftedMonomial (∑ j, C.radiusExponent p0 j • c.exponent j))) = addValReal (S.residueEval (S.liftedMonomial (c.radius p))) := by rw [e2]
    rw [(ExpansionFormula.xpow_mem_liftFieldAlgClosure_and_eval_xpow hS h1 (hsumΓ _)).2, (ExpansionFormula.xpow_mem_liftFieldAlgClosure_and_eval_xpow hS h1 hρΓ).2, hF.addValReal_valuePow _ (hsumΓ _),
      hF.addValReal_valuePow _ hρΓ] at e3
    exact e3
  refine ⟨C, cg, p0, hrat, ?_, hXh, hXt, ?_, ?_, ?_⟩
  ·
    obtain ⟨-, hle, hLI⟩ := towerChartLocalizationIndEtale S hSG L hL Cq hCq c M hMΓ hR
    have hO : D.boundaryNormalization = S.kummerNormalization := SetLike.ext (TerminalCase.mem_boundaryNormalization_iff_of_compat hV.1.toIsValidWithoutGoodOrDensity hS hC)
    have hRtt : Slicing.chartLocalizationAtCentre C = Curves.LocalToGlobal.localizationAt (S.chartScaledHenselization c M) S.residueEvalKernel := by
      show RationalCharts.localizationAt (S.chartScaledHenselization c M) (RingHom.ker eps.toRingHom) = _
      unfold RationalCharts.localizationAt Curves.LocalToGlobal.localizationAt
      congr 1
      ext z
      constructor
      · rintro ⟨a, b, hb, rfl⟩
        refine ⟨a, a.2, b, b.2, fun hbP => hb ?_, rfl⟩
        rw [RingHom.mem_ker]
        show eps b = 0
        rw [heps]; exact hbP
      · rintro ⟨a, ha, b, hb, hbP, rfl⟩
        refine ⟨⟨a, ha⟩, ⟨b, hb⟩, fun hk => hbP ?_, rfl⟩
        rw [RingHom.mem_ker] at hk
        have e1 : eps ⟨b, hb⟩ = 0 := hk
        rw [heps] at e1; exact e1
    show Slicing.IsLocalIndEtaleOver D.boundaryNormalization (Slicing.chartLocalizationAtCentre C)
    rw [hO, hRtt]; exact ⟨hle, hLI⟩
  ·
    obtain ⟨V, hV, hXV⟩ := hlam
    rw [hmon, hXV, smul_smul, hXX, one_smul]
    refine ⟨hV.1, ?_⟩
    rintro (i | i)
    · obtain ⟨g, hg, hgeq⟩ := hV.2 _ (Or.inl ⟨i, rfl⟩)
      refine ⟨g, hg, ?_⟩
      show V ((C.monomialParam i : C.R) : E) = ((C.monomialParam i : C.R) : E) * g
      rw [hxp i]; exact hgeq
    · have hi : (i : ℕ) < S.dim := by have := hC.r'_eq; have := hS.numRoots_le; omega
      have hsg : ((C.boundaryParam i : C.R) : E) = S.scaledParam M ⟨i, hi⟩ := by
        show ((toSubalgebraOrZero (S.chartScaledHenselization c M) (scaledBoundaryNat S M i) : S.chartScaledHenselization c M) : E) = _
        unfold scaledBoundaryNat toSubalgebraOrZero; rw [dif_pos hi, dif_pos (homR _)]
      obtain ⟨g, hg, hgeq⟩ := hV.2 _ (Or.inr ⟨⟨i, hi⟩, by have := hC.r'_eq; simp only; omega, rfl⟩)
      refine ⟨g, hg, ?_⟩
      show V ((C.boundaryParam i : C.R) : E) = ((C.boundaryParam i : C.R) : E) * g
      rw [hsg]; exact hgeq
  ·
    show Slicing.IsUnitIn C.R (C.laurentMonomial (-cg) * X ((C.u p0 : C.R) : E))
    rw [hmon, hu0']; exact hu
  ·
    intro hC0 a' ha' hne
    rw [ha0] at hC0 hne ⊢
    have hap : c.center p ≠ 0 := fun h => hC0 (by rw [h]; exact ExpansionFormula.lift_zero hS h1)
    rcases (hB p0).2.2 with h0 | ⟨-, -, -, hirr, haev, -, -, hpairs⟩
    · exact absurd (ha0.symm.trans h0) hC0
    have hPne : (C.centerPoly p0).map (algebraMap (Algebra.adjoin k (Set.range (C.centerParam p0))) E) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective _ E)).2 hirr.ne_zero
    have hmem : C.center p0 ∈ ((C.centerPoly p0).map (algebraMap (Algebra.adjoin k (Set.range (C.centerParam p0))) E)).roots := by
      rw [Polynomial.mem_roots hPne, Polynomial.IsRoot, Polynomial.eval_map_algebraMap]; exact haev
    rw [ha0] at hmem
    obtain ⟨⟨w, hw, b, hwb⟩, -⟩ := hpairs _ hmem a' ha' (Ne.symm hne)
    refine ⟨w, hw, b, hwb, ?_⟩
    obtain ⟨b', hb', rfl⟩ := hRU p0 p hp0 hap a' ha'
    have hb'ne : b' ≠ c.center p := fun h => hne (by rw [h])
    have hbK : b' ∈ algClosureInCompletion S.residueField := conj_mem_residueFieldAlgClosure hS (chart_centre_isAlgebraic hS hc p) hb'
    have hz : c.center p - b' ≠ 0 := sub_ne_zero.2 (Ne.symm hb'ne)
    have hzK : c.center p - b' ∈ algClosureInCompletion S.residueField := sub_mem haK hbK
    rw [hrh, hlatV]
    refine le_trans (le_of_eq ?_) (hcen hap b' hb' hb'ne)

    set v := ∑ j, b j • c.exponent j with hv
    have hvΓ : v ∈ divisibleValueGroup S.residueField := hsumΓ b
    rw [hmonb, ← ExpansionFormula.lift_sub hS h1 haK hbK] at hwb
    have hXv0 : S.liftedMonomial v ≠ 0 := X_ne_zero_of_coefficientFieldLifts_of_isStdRg h1 hS hvΓ
    have hw' : (w : E) = S.residueEvalInv ((c.center p - b') * S.frame.valuePow (-v)) := by
      rw [ExpansionFormula.lift_mul hS h1 hzK (hF.valuePow_mem _ (neg_mem hvΓ)), hwb]
      show _ = (w : E) * S.liftedMonomial v * S.liftedMonomial (-v)
      rw [mul_assoc, ← X_add_of_coefficientFieldLifts_of_isStdRg h1 hS hvΓ (neg_mem hvΓ), add_neg_cancel,
        X_zero_of_coefficientFieldLifts_of_isStdRg h1 hS, mul_one]
    have hzx : (c.center p - b') * S.frame.valuePow (-v) ∈ algClosureInCompletion S.residueField := mul_mem hzK (hF.valuePow_mem _ (neg_mem hvΓ))
    have hevw : S.residueEval (w : E) = (c.center p - b') * S.frame.valuePow (-v) := by
      rw [hw']; exact (ExpansionFormula.lift_mem_liftFieldAlgClosure_and_eval_lift hS h1 hzx).2
    have hn1 : ‖S.residueEval (w : E)‖ = 1 := by
      have hle : ‖C.toAmbient w‖ ≤ 1 := hCh.norm_toAmbient_le_one w
      have hnl : ¬ ‖C.toAmbient w‖ < 1 := fun hlt => ((hCh.not_isUnit_iff_norm_toAmbient_lt_one w).2 hlt) hw
      have e1 : C.toAmbient w = S.residueEval (w : E) := heps w
      rw [e1] at hle hnl
      exact le_antisymm hle (not_lt.1 hnl)
    rw [hevw] at hn1
    have hx0 : S.frame.valuePow (-v) ≠ 0 := hF.valuePow_ne_zero _ (neg_mem hvΓ)
    have hv0 : addValReal ((c.center p - b') * S.frame.valuePow (-v)) = 0 := by unfold addValReal; rw [hn1, Real.log_one, neg_zero]
    rw [Curves.Local.Derivations.addValReal_mul hz hx0, hF.addValReal_valuePow _ (neg_mem hvΓ)] at hv0
    linarith
