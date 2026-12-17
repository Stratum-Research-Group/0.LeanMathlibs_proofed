import Foliation.AllRanks.Local.TowerCharts.TowerChartWitnesses

universe u

namespace Foliation.AllRanks.Local.TowerCharts

open Curves.LocalToGlobal StrictHenselianSetting Curves.Local.Derivations Algebra RuleLists GradedData CodimOne.CurvesInputs TowerCharts IsLocalRing

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {S : StrictHenselianSetting k Ω E} {L : TowerChartList S} {Cq : Ω → ℝ} {c : TowerChart S.frame S.extendedTower} {M : Fin S.dim → ℝ}

theorem KT_eq_of_sameTowerData (hS : S.IsStandardRings) {D : Statement.RationalCharts.UniformizationData k Ω E} (hD : SameTowerData S D) : D.residueField = S.residueField := by
  apply le_antisymm
  · refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨a, rfl⟩
    have ha : (a : E) ∈ S.affineRing := by rw [← hD.A_eq]; exact a.2
    have hO : (a : E) ∈ S.localRing := mem_O_of_mem_A_of_isStdRg hS ha
    rw [hD.ρ_eq a, hS.residueEval_eq_residueMap _ hO]
    exact hS.residueMap_mem _ hO
  · intro z hz
    obtain ⟨h, hh, hres⟩ := hS.residueMap_surj z hz
    have hh' : h ∈ (S.localRing : Set E) := hh
    rw [hS.localRing_eq] at hh'
    obtain ⟨a, b, hb, rfl⟩ := hh'
    have hbne : S.residueEval (b : E) ≠ 0 := ev_ne_zero_of_not_mem_centrePrime hS b hb
    have haD : (a : E) ∈ D.A := by rw [hD.A_eq]; exact a.2
    have hbD : (b : E) ∈ D.A := by rw [hD.A_eq]; exact b.2
    have hmemA : S.residueEval (a : E) ∈ D.residueField := by
      rw [← hD.ρ_eq ⟨a, haD⟩]; exact IntermediateField.subset_adjoin _ _ ⟨⟨a, haD⟩, rfl⟩
    have hmemB : S.residueEval (b : E) ∈ D.residueField := by
      rw [← hD.ρ_eq ⟨b, hbD⟩]; exact IntermediateField.subset_adjoin _ _ ⟨⟨b, hbD⟩, rfl⟩
    have hbO : (b : E) ∈ S.strictHenselization := hS.kummerNormalization_le (o_le_oSharp_of_isStdRg hS (mem_O_of_mem_A_of_isStdRg hS b.2))
    have hbi : ((b : E))⁻¹ ∈ S.strictHenselization := inv_mem_strictHensel_of_isStdRg hS hbO hbne
    have haO : (a : E) ∈ S.strictHenselization := hS.kummerNormalization_le (o_le_oSharp_of_isStdRg hS (mem_O_of_mem_A_of_isStdRg hS a.2))
    have hbb : (b : E) ≠ 0 := fun h0 => hbne (by rw [h0]; exact StrictHenselianSetting.ev_zero_of_isStdRg hS)
    have e1 : S.residueEval ((b : E))⁻¹ = (S.residueEval (b : E))⁻¹ := by
      have := hS.residueEval_mul _ hbO _ hbi
      rw [mul_inv_cancel₀ hbb, StrictHenselianSetting.ev_one_of_isStdRg hS] at this
      exact eq_inv_of_mul_eq_one_right this.symm
    rw [← hres, ← hS.residueEval_eq_residueMap _ hh, div_eq_mul_inv, hS.residueEval_mul _ haO _ hbi, e1]
    exact mul_mem hmemA (inv_mem hmemB)

theorem addValReal_x_mem_divisibleValueGroup (hS : S.IsStandardRings) (j : Fin S.frame.valueRank) : addValReal (S.frame.valueCoord j) ∈ divisibleValueGroup S.residueField :=
  Submodule.subset_span ⟨S.frame.valueCoord j, ⟨hS.frame_standard.2.valueCoord_mem j, hS.frame_standard.2.valueCoord_ne_zero j⟩, rfl⟩

theorem towerChart_condA (hSG : IsGradedStandard S) {D : Statement.RationalCharts.UniformizationData k Ω E} (hD : SameTowerData S D) (hL : L.IsValid)
    (hLL : ListsMatch S D L) (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) (hm : MeetsTowerChartRules S L Cq c M) {mp : ℕ}
    (hmp : ClearsExponentDenominators S c mp)
    (rh : Fin (Fintype.card (TowerCoordIdx S)) → Fin S.frame.valueRank → ℤ) (je : Fin (Fintype.card (TowerCoordIdx S)) → ℕ)
    (e : (p : Fin (Fintype.card (TowerCoordIdx S))) → Fin (je p) → E)
    (P : (p : Fin (Fintype.card (TowerCoordIdx S))) → Polynomial (Algebra.adjoin k (Set.range (e p)))) :
    (towerChartOfRationalType S D c M (evAlgHom hSG.toIsStandardRings (towerRing_le_Osh hSG.toIsStandardRings (hasSettingValuationFacts_of_toIsStandardRings hSG.toIsStandardRings) hM hm)) mp (scaledGamCoeff S c mp)
      (expLatticeCoeff S c M D.numBoundary) rh je e P).MonomialCondition := by
  classical
  have hS : S.IsStandardRings := hSG.toIsStandardRings
  have hP : HasSettingValuationFacts S := hasSettingValuationFacts_of_toIsStandardRings hS
  have hc : c.IsTowerChart := hm.1
  have hF := hS.frame_standard.2
  have hlat : ∀ i, addValReal (S.residueEval (S.chartMonomialCoord c i)) = c.exponent i := fun i => by
    rw [(chartMonomialCoord_mem_liftFieldAlgClosure_and_ev_chartMonomialCoord_of_isStdRg hS hP.c1L7 hc i).2]; exact hF.addValReal_valuePow _ (hc.isBaseChart.exponent_mem i)
  have hxR : ∀ i, S.chartMonomialCoord c i ∈ S.chartScaledHenselization c M := fun i => chartMonomialCoord_mem_towerRing hS hP.c1L7 hc i
  have hxmon : ∀ b : Fin S.frame.valueRank → ℕ, ∏ j, ((toSubalgebraOrZero (S.chartScaledHenselization c M) (S.chartMonomialCoord c j) : S.chartScaledHenselization c M) : E) ^ b j =
      ∏ j, S.chartMonomialCoord c j ^ b j := fun b => Finset.prod_congr rfl fun j _ => by rw [coe_toSubalgebraOrZero (hxR j)]
  refine ⟨fun j => ⟨?_, ?_⟩, hmp.1, fun i => ?_, fun i => ?_, fun i => ?_, ?_, fun γ hγ => ?_, fun a ha => ?_,
    fun a ha => ?_, fun i => ?_⟩
  · show S.monomialCoordLift j ∈ D.K
    rw [hD.K_eq]
    obtain ⟨a, b, -, -, he⟩ := hS.residueCoordLift_fraction (.inl j)
    have he' : S.monomialCoordLift j = (a : E) / (b : E) := he
    rw [he']
    exact div_mem (hS.affineRing_le a.2) (hS.affineRing_le b.2)
  · exact CodimOne.CurvesInputs.residueCoordLift_ne_zero hS (.inl j) (hF.valueCoord_ne_zero j)
  · show ((toSubalgebraOrZero (S.chartScaledHenselization c M) (S.chartMonomialCoord c i) : S.chartScaledHenselization c M) : E) ^ mp = ∏ j, S.monomialCoordLift j ^ scaledGamCoeff S c mp i j
    rw [coe_toSubalgebraOrZero (hxR i)]
    have hKa : c.monomial i ∈ algClosureInCompletion S.residueField := chart_coord_mem_Ka_of_chartRingsRegularHenselisation_of_isStdRg hS hP.c1L7 hc (.inl i)
    have hxK : ∀ j, S.frame.valueCoord j ∈ algClosureInCompletion S.residueField := fun j => Foliation.Curves.LocalToGlobal.StrictHenselianSetting.mem_algClosureInCompletion_of_mem_residueField (hF.valueCoord_mem j)
    have hΩ : c.monomial i ^ mp = ∏ j, S.frame.valueCoord j ^ scaledGamCoeff S c mp i j := by
      rw [show c.monomial i = S.frame.valuePow (c.exponent i) from rfl, ← xpow_nsmul hF (hc.isBaseChart.exponent_mem i) mp,
        show mp • c.exponent i = ((mp : ℤ) • c.exponent i) by rw [natCast_zsmul], scaledGamCoeff_spec hmp i,
        xpow_finset_sum hF _ _ (fun j _ => zsmul_mem (addValReal_x_mem_divisibleValueGroup hS j) _)]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [xpow_zsmul hF (addValReal_x_mem_divisibleValueGroup hS j), hF.valuePow_valueCoord j]
    have e1 : S.chartMonomialCoord c i = S.residueEvalInv (c.monomial i) := rfl
    rw [e1, ← up_pow_of_coefficientFieldLifts_of_isStdRg hP.b2L1 hS hKa, hΩ, up_prod_zpow hS hP.b2L1 _ _ _ hxK]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [show S.frame.valueCoord j = S.residueCoord (.inl j) from rfl, Foliation.Curves.LocalToGlobal.StrictHenselianSetting.residueEvalInv_residueCoord_of_isStandardRings hS hP.b2L1]
    rfl
  · show S.residueEval ((toSubalgebraOrZero (S.chartScaledHenselization c M) (S.chartMonomialCoord c i) : S.chartScaledHenselization c M) : E) ≠ 0
    rw [coe_toSubalgebraOrZero (hxR i), (chartMonomialCoord_mem_liftFieldAlgClosure_and_ev_chartMonomialCoord_of_isStdRg hS hP.c1L7 hc i).2]
    exact hF.valuePow_ne_zero _ (hc.isBaseChart.exponent_mem i)
  · show addValReal (S.residueEval ((toSubalgebraOrZero (S.chartScaledHenselization c M) (S.chartMonomialCoord c i) : S.chartScaledHenselization c M) : E)) ∈ divisibleValueGroup D.residueField
    rw [coe_toSubalgebraOrZero (hxR i), hlat i, KT_eq_of_sameTowerData hS hD]
    exact hc.isBaseChart.exponent_mem i
  · have e : (fun i => addValReal (S.residueEval ((toSubalgebraOrZero (S.chartScaledHenselization c M) (S.chartMonomialCoord c i) : S.chartScaledHenselization c M) : E))) = c.exponent := funext fun i => by
      rw [coe_toSubalgebraOrZero (hxR i), hlat i]
    show LinearIndependent ℤ (fun i => addValReal (S.residueEval ((toSubalgebraOrZero (S.chartScaledHenselization c M) (S.chartMonomialCoord c i) : S.chartScaledHenselization c M) : E)))
    rw [e]; exact hc.isBaseChart.exponent_linearIndependent
  · have hγ' : γ ∈ L.positiveValues := by rw [hLL.2.1]; exact hγ
    obtain ⟨b, hb1, hb⟩ := exists_pos_coeffs_gam_of_mem_Pos hS hP hL hm hγ'
    refine ⟨b, hb1, ?_⟩
    rw [hb]
    refine Finset.sum_congr rfl fun i _ => ?_
    show (b i : ℝ) * c.exponent i = (b i : ℝ) * addValReal (S.residueEval ((toSubalgebraOrZero (S.chartScaledHenselization c M) (S.chartMonomialCoord c i) : S.chartScaledHenselization c M) : E))
    rw [coe_toSubalgebraOrZero (hxR i), hlat i]
  · have ha' : (a : E) ∈ L.monomials := by rw [hLL.1]; exact Finset.mem_image_of_mem _ ha
    obtain ⟨v, hv, hv0, hvi, b, hb⟩ := exists_unit_mul_prod_chartMonomialCoord_of_mem_Mon hS hP hL hM hm ha'
    refine ⟨⟨v, hv⟩, IsUnit.of_mul_eq_one (⟨v⁻¹, hvi⟩ : S.chartScaledHenselization c M) (Subtype.ext (mul_inv_cancel₀ hv0)), b, ?_⟩
    show (a : E) = v * ∏ j, ((toSubalgebraOrZero (S.chartScaledHenselization c M) (S.chartMonomialCoord c j) : S.chartScaledHenselization c M) : E) ^ b j
    rw [hxmon b, hb]
  · have ha' : (a : E) ∈ L.divisors := by rw [hLL.2.2]; exact Finset.mem_image_of_mem _ ha
    obtain ⟨g, hg, hdd⟩ := exists_prod_chartMonomialCoord_mul_of_mem_Div hS hP hL hM hm ha'
    refine ⟨⟨g, hg⟩, ?_⟩
    show (a : E) = (∏ i, ((toSubalgebraOrZero (S.chartScaledHenselization c M) (S.chartMonomialCoord c i) : S.chartScaledHenselization c M) : E)) * g
    rw [hdd]
    congr 1
    exact Finset.prod_congr rfl fun j _ => (coe_toSubalgebraOrZero (hxR j)).symm
  · have hi : (i : ℕ) < S.dim := lt_of_lt_of_le (by rw [← hD.r'_eq]; exact i.2) hS.numRoots_le
    have hl := mem_divisibleValueGroup_and_Lat_of_meetsTowerChartRules hm hM ⟨i, hi⟩
    have hom : scaledBoundaryNat S M i = S.scaledParam M ⟨i, hi⟩ := by unfold scaledBoundaryNat; rw [dif_pos hi]
    have hωR : scaledBoundaryNat S M i ∈ S.chartScaledHenselization c M := by rw [hom]; exact omega_mem_R' c M _
    show D.n i = ((toSubalgebraOrZero (S.chartScaledHenselization c M) (scaledBoundaryNat S M i) : S.chartScaledHenselization c M) : E) *
      ∏ j, ((toSubalgebraOrZero (S.chartScaledHenselization c M) (S.chartMonomialCoord c j) : S.chartScaledHenselization c M) : E) ^ expLatticeCoeff S c M D.numBoundary i j
    rw [coe_toSubalgebraOrZero hωR, hom, hD.n_eq i ⟨i, hi⟩ rfl]
    have hX : ∏ j, ((toSubalgebraOrZero (S.chartScaledHenselization c M) (S.chartMonomialCoord c j) : S.chartScaledHenselization c M) : E) ^ expLatticeCoeff S c M D.numBoundary i j = S.liftedMonomial (M ⟨i, hi⟩) := by
      have h1 : ∀ j, ((toSubalgebraOrZero (S.chartScaledHenselization c M) (S.chartMonomialCoord c j) : S.chartScaledHenselization c M) : E) = S.residueEvalInv (c.monomial j) := fun j => coe_toSubalgebraOrZero (hxR j)
      simp_rw [h1]
      rw [← up_prod_zpow hS hP.b2L1 Finset.univ (fun j => c.monomial j) (expLatticeCoeff S c M D.numBoundary i)
          (fun j => chart_coord_mem_Ka_of_chartRingsRegularHenselisation_of_isStdRg hS hP.c1L7 hc (.inl j)),
        ← xpow_sum_zsmul_gam hF hc.isBaseChart, ← expLatticeCoeff_spec i hi hl.2]
      show S.residueEvalInv (S.frame.valuePow (expNat S M i)) = S.residueEvalInv (S.frame.valuePow (M ⟨i, hi⟩))
      unfold expNat; rw [dif_pos hi]
    rw [hX]
    show S.regularParams ⟨i, hi⟩ = S.regularParams ⟨i, hi⟩ / S.liftedMonomial (M ⟨i, hi⟩) * S.liftedMonomial (M ⟨i, hi⟩)
    rw [div_mul_cancel₀ _ (RuleLists.X_ne_zero_of_mem_divisibleValueGroup hS hP.b2L1 (hM _))]

end Foliation.AllRanks.Local.TowerCharts
