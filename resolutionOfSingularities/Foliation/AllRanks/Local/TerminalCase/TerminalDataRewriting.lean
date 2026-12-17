import Foliation.AllRanks.Local.TerminalCase.NormalModuleRefinedBasis
import Foliation.AllRanks.Local.TerminalCase.SettingGradingAndLift
import Foliation.AllRanks.Local.TerminalCase.UnconditionalFrameAndLattices
import Foliation.AllRanks.Local.TerminalCase.TerminalCaseConclusion
import Foliation.AllRanks.Local.TerminalCase.LieDerivativeMatrixInCompletion

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.Local.Derivations Curves.Local.ThickTowers Curves.Local.NormalModule Foliation.AllRanks.Local.DenseDecomposition DenseDecomposition DenseTowers SplittingOperator Splitting LieAlgebroid Statement TerminalCase Curves.LocalToGlobal GradedData TowerCharts Statement.RationalCharts Matrix

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

set_option maxHeartbeats 1600000 in

theorem terminalData_rewritten_after_change_of_basis : ExistsTerminalDataOverSetting (k := k) (Ω := Ω) (E := E) := by
  classical
  intro n ρ D ch hk hok hIm bd hbd T₁ T₂ htl1 htl2 hterm P T₁' hBr fr hfr abar bbar h0d Ty g τ₀ η₀ hT0 R0 hR0c
    hR0eta hR0gam hR0a L hL znew T' nnew bnew Z hZ S hSG hC hSO
  obtain ⟨F, X, al, e', nl, bl, c2, om⟩ := ch
  obtain ⟨KTv, Frv, Tv, nzv, zv, T'v, Kv, Av, pTv, Ov, resv, ev, r'v, mv, nv, Oshv, Oshhv, evv, Dcv, c0v, posv,
    lxv, ltv, lyv, blkv, alphav⟩ := S
  obtain ⟨KT_eq, Fr_eq, T_eq, nz_eq, z_eq, T'_eq, e_eq, n_compl⟩ := hSO
  have hr := hC.r'_eq
  have hK := hC.K_eq
  dsimp only at KT_eq Fr_eq T_eq nz_eq z_eq T'_eq e_eq hr hK
  subst KT_eq
  have hF : F = Frv := (eq_of_heq Fr_eq).symm
  subst hF
  subst T_eq
  have hnz : c2 = nzv := nz_eq.symm
  subst hnz
  have hz : znew = zv := (eq_of_heq z_eq).symm
  subst hz
  have hT' : T' = T'v := T'_eq.symm
  subst hT'
  subst hr
  subst hK
  have he : e' = ev - D.numBoundary := by omega
  subst he

  have hV : D.IsValidWithoutGoodOrDensity n ρ := hok.isValid.1.toIsValidWithoutGoodOrDensity
  obtain ⟨hloc, -⟩ := hV.isNormalized
  have hSt := hSG.toIsStandardRings
  have hle : D.numBoundary ≤ ev := by omega
  have hstd : IsStandardFramedSetup D.residueField F := hok.isStandardFrame
  haveI : Fintype (LieAlgebroid.KummerGradingGroup D) := @Fintype.ofFinite _ (finite_kummerGradingGroup D n ρ hok.isValid)
  obtain ⟨hPu, -, -, hTD⟩ := hBr
  obtain ⟨hSL1, hSL2, hD7j⟩ := l4_D7St D.residueField F hstd (LieAlgebroid.KummerGradingGroup D) _ hTD fr hfr L hL Z hZ.isZNOut
  set Q1 : Matrix (Fin c2) (Fin c2) Ω := Z.refinedBasis₁ with hQ1def
  have hQ1u : IsUnit Q1.det := by
    have := hSL1.1; rw [Matrix.det_mul] at this; exact isUnit_of_mul_isUnit_right this
  have hQ2u : IsUnit Z.refinedBasis₂.det := by
    have := hSL2.1; rw [Matrix.det_mul] at this; exact isUnit_of_mul_isUnit_right this
  have hRu : IsUnit (Q1 * P).det := by rw [Matrix.det_mul]; exact hQ1u.mul hPu
  have hom' : ∀ a, (terminalBlockData F Ty g R0 znew).liftToNormal ((terminalBlockData F Ty g R0 znew).relativeDifferentialDense a) = ∑ m, (Q1 * P) a m • om m := by
    intro a
    rw [hZ.preimage_dz_eq a]
    exact sum_smul_sum_smul_eq_mul om Q1 P a
  obtain ⟨hlift, hliftO, hdet, hdinv⟩ := exists_matrix_lift_of_det_isUnit hSt fr.frameMatrix hfr.frameMatrix_mem_field hfr.frameMatrix_det_isUnit
  have hO := mem_boundaryNormalization_iff_of_compat hV hSt hC
  refine ⟨{ ρ := ρ, anchor := bd.anchor, structConst := bd.structureConstants, boundaryCoeff := bd.boundaryCoefficients
            connMatrix₁ := fun j => Statement.gaugeTransform (bd.anchor j) (Statement.gaugeTransform (bd.anchor j) (bd.firstConnectionMatrix j) P) Q1
            connMatrix₂ := fun j => Statement.gaugeTransform (bd.anchor j) (bd.secondConnectionMatrix j) Z.refinedBasis₂
            decomp₁ := decompositionChangeOfBasis T₁' Z.refinedBasis₁
            decomp₂ := decompositionChangeOfBasis T₂ Z.refinedBasis₂
            degree := fun j => gradingDegree D (al j)
            degreeModule₂ := L.adaptedDegree₂
            frame := ⟨fr.frameExponent, fr.frameMatrix, fr.frameDegree⟩
            adaptedExponent₁ := L.adaptedExponent₁, adaptedExponent₂ := L.adaptedExponent₂, tower := Ty, towerShift := g, τ₀ := τ₀, η₀ := η₀, boundaryResidue := abar, coordResidue := bbar
            baseChart := R0, foliation := D.F, derivBasis := X
            derivDegree := fun j => extendExponentsByZero D _ (al j)
            completionDegree := fun l => extendExponentsByZero D _ (bnew l)
            grading := gradingOfExponents hle
            frameLift := hlift }, ?_, rfl, Equiv.refl _, fun j => ⟨rfl, rfl⟩⟩
  refine
    { isStdG := hSG
      isTerminalData := ?_
      isTerminalFrame := ⟨hfr.frameExponent_mem_divisibleValueGroup, hfr.frameMatrix_mem_field, hfr.frameMatrix_det_isUnit, hfr.frameMatrix_homogeneous, hfr.scaledFrameMatrix_isLatticeBasis⟩
      terminalTower_spec := ⟨h0d, hT0⟩
      tower_eq_rescaled := rfl
      baseChart_spec := ⟨hR0c, hR0eta, hR0gam, hR0a⟩
      denseBlock_derivationFree := hZ.derivationFree
      connection₁_spec := ?_
      connection₂_spec := ?_
      adaptedExponent₁_mem_divisibleValueGroup := hL.adaptedExponent₁_mem_divisibleValueGroup
      adaptedExponent₂_mem_divisibleValueGroup := hL.adaptedExponent₂_mem_divisibleValueGroup
      adaptedConnMatrix₁_integral := ?_
      adaptedConnMatrix₂_integral := ?_
      derivBasis_mem := fun j => ⟨(hok.isHomogeneousBasis.inTTxi j).1, (isLogDerivation_boundaryNormalization_iff_isLogDerivation hV hSt hC _).1 (hok.isHomogeneousBasis.inTTxi j).2⟩
      derivBasis_spans := ?_
      derivBasis_linearIndependent := hok.isHomogeneousBasis.linearIndependent
      grading_eq_zero_iff := gradingOfExponents_eq_zero_iff hV hle hC
      grading_surjective := gradingOfExponents_surjective hle
      derivBasis_homogeneous := fun j => ⟨isHomogeneousDerivation_extendExponentsByZero hle hC (hok.isHomogeneousBasis.isHomogeneous j),
        (gradingOfExponents_extendExponentsByZero hle (al j)).symm⟩
      completionParam_homogeneous := ?_
      anchor_eq_ev := ?_
      structConst_eq_ev := ?_
      boundaryCoeff_eq_ev := ?_
      frameLift_ev := hliftO
      frameLift_det_inv_mem := ⟨hdet, hdinv⟩ }
  ·
    exact
      { isAlgebroid := hTD.isAlgebroid
        flat₁ := moduleChangeOfBasis_flat hTD.isAlgebroid.basisAnchor_bracket _ hTD.flat₁ Z.refinedBasis₁ hQ1u
        flat₂ := moduleChangeOfBasis_flat hTD.isAlgebroid.basisAnchor_bracket _ hTD.flat₂ Z.refinedBasis₂ hQ2u
        noNilpotent := isotropyActsNonNilpotently_moduleChangeOfBasis _ hTD.noNilpotent Z.refinedBasis₂ hQ2u
        decomp₁_isTurrittin := decompositionChangeOfBasis_isTurrittin T₁' Z.refinedBasis₁ hQ1u hTD.decomp₁_isTurrittin
        decomp₂_isTurrittin := decompositionChangeOfBasis_isTurrittin T₂ Z.refinedBasis₂ hQ2u hTD.decomp₂_isTurrittin
        structConst_mem_khat := hTD.structConst_mem_khat
        boundaryCoeff_mem_khat := hTD.boundaryCoeff_mem_khat
        connMatrix₁_mem_khat := fun j l l' => by
          obtain ⟨Dj, hext, hB⟩ := hbd.isFirstConnection j
          show Statement.gaugeTransform (bd.anchor j) (Statement.gaugeTransform (bd.anchor j) (bd.firstConnectionMatrix j) P) Q1 l l' ∈ completionIn D.residueField
          rw [gauge_gauge_eq_gauge_mul _ _ _ _ hPu]
          exact lieDerivative_matrix_mem_completionIn hstd (rescaledTower F Ty g) c2 znew (rescaledChart R0 g) hZ.derivationFree om hok.isFirstNormalBasis.1
            hok.isFirstNormalBasis.2.1 (Q1 * P) hRu (fun l => (hom' l).symm) (bd.anchor j) (hTD.isAlgebroid.basisAnchor_mem j)
            (anchor_maps_KT hV (hok.isHomogeneousBasis.inTTxi j) (hbd.isResidueDerivation j)) Dj hext (bd.firstConnectionMatrix j) hB l l'
        connMatrix₂_mem_khat := fun j => gauge_mem_completionIn_of_rational_basis (bd.anchor j)
          (anchor_maps_KT hV (hok.isHomogeneousBasis.inTTxi j) (hbd.isResidueDerivation j)) (bd.secondConnectionMatrix j) Z.refinedBasis₂ (hTD.connMatrix₂_mem_khat j) hZ.isZNOut.refinedBasis₂_mem_field
        anchor_commutes_galois := hTD.anchor_commutes_galois
        anchor_eq_zero_of_degree_ne_zero := hTD.anchor_eq_zero_of_degree_ne_zero
        structConst_homogeneous := hTD.structConst_homogeneous
        connMatrix₁_eq_zero_of_degree_ne_zero := fun j hj => by
          obtain ⟨h0, -⟩ := hTD.anchor_eq_zero_of_degree_ne_zero j hj
          have h1 := hTD.connMatrix₁_eq_zero_of_degree_ne_zero j hj
          show Statement.gaugeTransform (bd.anchor j) (Statement.gaugeTransform (bd.anchor j) (bd.firstConnectionMatrix j) P) Q1 = 0
          have h1' : Statement.gaugeTransform (bd.anchor j) (bd.firstConnectionMatrix j) P = 0 := h1
          rw [h1']
          have h0' : bd.anchor j = 0 := h0
          rw [h0']
          exact gauge_zero_zero _
        connMatrix₂_homogeneous := fun j => gauge_homogeneous_of_homogeneous_basis (bd.anchor j) (gradingDegree D (al j))
          (fun h => (hTD.anchor_eq_zero_of_degree_ne_zero j h).1) _ L.adaptedDegree₂ (bd.secondConnectionMatrix j) Z.refinedBasis₂ hQ2u (hTD.connMatrix₂_homogeneous j) (fun i l h => hZ.isZNOut.refinedBasis₂_homogeneous i l h)
        tauSeminorm_le_anchorOrder := hTD.tauSeminorm_le_anchorOrder }
  ·
    intro j
    obtain ⟨Dj, hext, hB⟩ := hbd.isFirstConnection j
    refine ⟨Dj, hext, fun a => ?_⟩
    show lieDeriv hext ((terminalBlockData F Ty g R0 znew).liftToNormal ((terminalBlockData F Ty g R0 znew).relativeDifferentialDense a)) =
      ∑ b, Statement.gaugeTransform (bd.anchor j) (Statement.gaugeTransform (bd.anchor j) (bd.firstConnectionMatrix j) P) Q1 a b •
        (terminalBlockData F Ty g R0 znew).liftToNormal ((terminalBlockData F Ty g R0 znew).relativeDifferentialDense b)
    have h1 := leibniz_change_of_basis (lieDeriv hext) (bd.anchor j) om (fun c => lieDeriv_sum_smul hext c om)
      (bd.firstConnectionMatrix j) hB (Q1 * P) hRu a
    rw [← hom' a] at h1
    rw [gauge_gauge_eq_gauge_mul _ _ _ _ hPu, h1]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hom' b]
  ·
    intro j l
    obtain ⟨b, hbO, hbJ, hbR⟩ := connection₂_matrix_in_refinedBasis hV (hok.isHomogeneousBasis.inTTxi j).2 (hIm (X j) (hok.isHomogeneousBasis.inTTxi j)).1
      (hbd.isResidueDerivation j).2 nl nnew (bd.secondConnectionMatrix j) Z.refinedBasis₂ hQ2u (hbd.isSecondConnection j) hZ.residueClass_spec l
    refine ⟨b, fun l' => (hO _).1 (hbO l'), ?_, fun l' => ev_eq_of_isResidue hV hSt hC (hbR l')⟩
    have key := inSqAddBoundaryIdeal_of_memMaxSqAddBoundary hV hSt hC hbJ
    dsimp only [completionParam]
    simp only [n_compl]
    exact key
  · intro j
    exact isIntegralMatrix_gauge_moduleChangeOfBasis (A := bd.toAlgebroid) ⟨c2, fun j => Statement.gaugeTransform (bd.anchor j) (bd.firstConnectionMatrix j) P⟩ Q1 hQ1u
      (fr.scaledFrameMatrix F j) (monomialDiagonal F L.adaptedExponent₁) (hD7j j).1
  · intro j
    exact isIntegralMatrix_gauge_moduleChangeOfBasis (A := bd.toAlgebroid) bd.secondNormalModule Z.refinedBasis₂ hQ2u (fr.scaledFrameMatrix F j) (monomialDiagonal F L.adaptedExponent₂)
      (hD7j j).2.1
  · intro Y hY hYL
    obtain ⟨c, hc, e⟩ := hok.isHomogeneousBasis.spans Y ⟨hY, (isLogDerivation_boundaryNormalization_iff_isLogDerivation hV hSt hC _).2 hYL⟩
    exact ⟨c, fun j => (hO _).1 (hc j), e⟩
  · intro l
    refine ⟨?_, ?_⟩
    · rw [isHomog_iff_isHomogeneousOfDegree_restrictExponents hle hC, restrictExponents_extendExponentsByZero]
      dsimp only [completionParam]
      rw [n_compl l]
      exact hZ.isParCompl.isHomogeneous l
    · show L.adaptedDegree₂ l = _
      rw [gradingOfExponents_extendExponentsByZero]; exact (hZ.degree_eq l).symm
  · intro j w hw
    have hwD := (hO _).2 hw
    have hXw := (hok.isHomogeneousBasis.inTTxi j).2.1 w hwD
    refine ⟨(hO _).1 hXw, ?_⟩
    rw [ev_eq_sharpResidue_of_compat hV hSt hC hwD, ev_eq_sharpResidue_of_compat hV hSt hC hXw]
    exact (hbd.isResidueDerivation j).2 w hwD _ _ (sharpResidue_spec hV hwD) (sharpResidue_spec hV hXw)
  · intro a b
    obtain ⟨c, hc, e, hr⟩ := hbd.isStructureConstants a b
    exact ⟨c, fun m => (hO _).1 (hc m), e, fun m => ev_eq_of_isResidue hV hSt hC (hr m)⟩
  · intro a i
    show _ = bd.boundaryCoefficients a i
    have hn : boundaryParam _ i = D.n i := boundaryNat_eq_of_lt hle hC i
    rw [hn]
    exact ev_eq_of_isResidue hV hSt hC (hbd.isBoundaryCoefficients a i)

end Foliation.AllRanks.Local.TerminalCase
