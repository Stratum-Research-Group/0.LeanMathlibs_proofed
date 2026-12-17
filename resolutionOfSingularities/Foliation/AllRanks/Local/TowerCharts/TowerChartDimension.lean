import Foliation.AllRanks.Local.TowerCharts.TowerChartResidueField

universe u

namespace Foliation.AllRanks.Local.TowerCharts

open Curves.LocalToGlobal StrictHenselianSetting Curves.Local.Derivations Curves.Local.ThickTowers GradedData RuleLists TowerCharts

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {S : StrictHenselianSetting k Ω E} {L : TowerChartList S} {Cq : Ω → ℝ} {c : TowerChart S.frame S.extendedTower} {M : Fin S.dim → ℝ}
  {D : Statement.RationalCharts.UniformizationData k Ω E} {mp : ℕ} {qx : Fin S.frame.valueRank → Fin S.frame.valueRank → ℤ} {nexp : Fin D.numBoundary → Fin S.frame.valueRank → ℤ}
  {rh : Fin (Fintype.card (TowerCoordIdx S)) → Fin S.frame.valueRank → ℤ} {je : Fin (Fintype.card (TowerCoordIdx S)) → ℕ}
  {e : (p : Fin (Fintype.card (TowerCoordIdx S))) → Fin (je p) → E}
  {P : (p : Fin (Fintype.card (TowerCoordIdx S))) → Polynomial (Algebra.adjoin k (Set.range (e p)))}

theorem towerChart_trdeg_eq (hSG : IsGradedStandard S) (hD : SameTowerData S D) (hc : c.IsTowerChart) (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField)
    (eps : S.chartScaledHenselization c M →ₐ[k] Ω) :
    Algebra.trdeg k D.K = (towerChartOfRationalType S D c M eps mp qx nexp rh je e P).r + D.numBoundary +
      (towerChartOfRationalType S D c M eps mp qx nexp rh je e P).c + (towerChartOfRationalType S D c M eps mp qx nexp rh je e P).d := by
  have hS := hSG.toIsStandardRings
  have hP : HasSettingValuationFacts S := hasSettingValuationFacts_of_toIsStandardRings hS
  show Algebra.trdeg k D.K = (S.frame.valueRank : Cardinal) + (D.numBoundary : Cardinal) + (Fintype.card (TowerCoordIdx S) : Cardinal) +
    (S.frame.residueTrdeg : Cardinal)
  rw [hD.K_eq, trdeg_K_eq_trdeg_E hS, trdeg_E_eq_e_add_card_idx hS hP hc hM, hD.r'_eq]
  have hr := hS.numRoots_le
  have h1 : Fintype.card (TowerCoordIdx S) = Fintype.card S.extendedTower.Index + (S.dim - S.numRoots) := by
    rw [Fintype.card_sum, Fintype.card_fin]
  have h2 : Fintype.card S.CoordIndex = S.frame.valueRank + (S.frame.residueTrdeg + Fintype.card S.extendedTower.Index) := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  have h3 : S.dim + Fintype.card S.CoordIndex = S.frame.valueRank + S.numRoots + Fintype.card (TowerCoordIdx S) + S.frame.residueTrdeg := by
    rw [h1, h2]; omega
  rw [h3]
  push_cast
  rfl

theorem aeval_t_mem_kap (hc : c.IsTowerChart) (f : MvPolynomial (Fin S.frame.residueTrdeg) k) :
    MvPolynomial.aeval S.frame.residueCoord f ∈ c.residueField := by
  have h : MvPolynomial.aeval S.frame.residueCoord f ∈ (MvPolynomial.aeval (R := k) S.frame.residueCoord).range := ⟨f, rfl⟩
  rw [MvPolynomial.aeval_range] at h
  exact Curves.Local.Uniformization.paramField_le_kap hc (IntermediateField.algebra_adjoin_le_adjoin k _ h)

theorem up_aeval_t_eq_aeval_lt (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) (f : MvPolynomial (Fin S.frame.residueTrdeg) k) :
    S.residueEvalInv (MvPolynomial.aeval S.frame.residueCoord f) = MvPolynomial.aeval S.transcendentalCoordLift f := by
  rw [CodimOne.CurvesInputs.up_aeval_t_eq_aeval_transcendentalCoordLifts_of_isStdRg hS f, lt_eq_tE_rg hS hP]

theorem towerChart_residue_isAlgebraic (hSG : IsGradedStandard S) (hD : SameTowerData S D) (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField)
    (hm : MeetsTowerChartRules S L Cq c M) :
    ∀ a ∈ D.residueField, ‖a‖ ≤ 1 → ∃ Q : Polynomial E, Q ≠ 0 ∧
      (∀ i, Q.coeff i ∈ (towerChartOfRationalType S D c M (evAlgHom hSG.toIsStandardRings (towerRing_le_Osh hSG.toIsStandardRings (hasSettingValuationFacts_of_toIsStandardRings hSG.toIsStandardRings) hM hm)) mp qx nexp rh
        je e P).κ) ∧
      ‖Q.sum (fun i q => (towerChartOfRationalType S D c M (evAlgHom hSG.toIsStandardRings (towerRing_le_Osh hSG.toIsStandardRings (hasSettingValuationFacts_of_toIsStandardRings hSG.toIsStandardRings) hM hm)) mp qx nexp rh
        je e P).epsExtended q * a ^ i)‖ < 1 := by
  intro a ha ha1
  have hS := hSG.toIsStandardRings
  have hP : HasSettingValuationFacts S := hasSettingValuationFacts_of_toIsStandardRings hS
  have hc : c.IsTowerChart := hm.1
  rw [KT_eq_of_sameTowerData hS hD] at ha
  obtain ⟨P0, hP0, hlt⟩ := hS.frame_standard.2.residueField_algebraic a ha ha1
  have hInd : Function.Injective (MvPolynomial.aeval (R := k) S.transcendentalCoordLift) :=
    (CodimOne.CurvesInputs.residueCoordLift_algebraicIndependent hS hP.b2L1).comp (fun j : Fin S.frame.residueTrdeg => (Sum.inr (Sum.inl j) : S.CoordIndex))
      (fun a b h => by simpa using h)
  have htInj : Function.Injective (MvPolynomial.aeval (R := k) S.frame.residueCoord) := by
    intro f g hfg
    by_contra hne
    have h1 := hS.frame_standard.2.residueCoord_algIndep (f - g) (sub_ne_zero.2 hne)
    rw [map_sub, hfg, sub_self, norm_zero] at h1
    exact zero_ne_one h1
  have hmemK : ∀ f, MvPolynomial.aeval S.transcendentalCoordLift f ∈ IntermediateField.adjoin k (S.residueEvalInv '' (c.residueField : Set Ω)) := fun f => by
    rw [← up_aeval_t_eq_aeval_lt hS hP f]
    exact IntermediateField.subset_adjoin _ _ ⟨_, aeval_t_mem_kap hc f, rfl⟩
  have heps : ∀ f, (towerChartOfRationalType S D c M (evAlgHom hSG.toIsStandardRings (towerRing_le_Osh hSG.toIsStandardRings (hasSettingValuationFacts_of_toIsStandardRings hSG.toIsStandardRings) hM hm)) mp qx nexp rh
        je e P).epsExtended (MvPolynomial.aeval S.transcendentalCoordLift f) = MvPolynomial.aeval S.frame.residueCoord f := fun f => by
    have hk := aeval_t_mem_kap hc f
    have hR : MvPolynomial.aeval S.transcendentalCoordLift f ∈ S.chartScaledHenselization c M := by
      rw [← up_aeval_t_eq_aeval_lt hS hP f]
      exact CodimOne.CurvesInputs.up_mem_R_of_mem_chartRing_of_coefficientFieldLifts_of_isStdRg hS hP.c1L7 hc hP.b2L1 le_rfl (CodimOne.CurvesInputs.mem_chartRing_top_of_mem_kap hk) M
    have hR' : MvPolynomial.aeval S.transcendentalCoordLift f ∈ (towerChartOfRationalType S D c M (evAlgHom hSG.toIsStandardRings (towerRing_le_Osh hSG.toIsStandardRings (hasSettingValuationFacts_of_toIsStandardRings hSG.toIsStandardRings) hM hm))
      mp qx nexp rh je e P).R := hR
    unfold Statement.RationalCharts.RationalChart.epsExtended
    rw [dif_pos hR']
    show S.residueEval (MvPolynomial.aeval S.transcendentalCoordLift f) = _
    rw [← up_aeval_t_eq_aeval_lt hS hP f]
    exact CodimOne.CurvesInputs.ev_up_of_isStdRg hS (CodimOne.CurvesInputs.mem_Ka_of_mem_kap_of_isStdRg hS hP.c1L7 hc hk)
  refine ⟨P0.map (MvPolynomial.aeval S.transcendentalCoordLift).toRingHom, (Polynomial.map_ne_zero_iff hInd).2 hP0, fun i => ?_, ?_⟩
  · rw [Polynomial.coeff_map]; exact hmemK _
  · refine lt_of_eq_of_lt (congrArg norm ?_) hlt
    rw [Polynomial.sum_def, Polynomial.eval_eq_sum, Polynomial.sum_def,
      Polynomial.support_map_of_injective _ hInd, Polynomial.support_map_of_injective _ htInj]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Polynomial.coeff_map, Polynomial.coeff_map]
    exact congrArg (· * a ^ n) (heps _)

end Foliation.AllRanks.Local.TowerCharts
