import Foliation.AllRanks.Local.TowerCharts.GaussMinpolyAndAdjoinEquiv

universe u

namespace Foliation.AllRanks.Local.TowerCharts

open Curves.LocalToGlobal StrictHenselianSetting Curves.Local.Derivations RuleLists GradedData TowerCharts

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {S : StrictHenselianSetting k Ω E} {c : TowerChart S.frame S.extendedTower} {M : Fin S.dim → ℝ}
  {D : Statement.RationalCharts.UniformizationData k Ω E} {eps : S.chartScaledHenselization c M →ₐ[k] Ω} {mp : ℕ} {qx : Fin S.frame.valueRank → Fin S.frame.valueRank → ℤ}
  {nexp : Fin D.numBoundary → Fin S.frame.valueRank → ℤ}
  {rh : Fin (Fintype.card (TowerCoordIdx S)) → Fin S.frame.valueRank → ℤ} {je : Fin (Fintype.card (TowerCoordIdx S)) → ℕ}
  {e : (p : Fin (Fintype.card (TowerCoordIdx S))) → Fin (je p) → E}
  {P : (p : Fin (Fintype.card (TowerCoordIdx S))) → Polynomial (Algebra.adjoin k (Set.range (e p)))}

theorem coe_toSubalgebraOrZero_chartMonomialCoord (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) (hc : c.IsTowerChart) (j : Fin S.frame.valueRank) :
    ((toSubalgebraOrZero (S.chartScaledHenselization c M) (S.chartMonomialCoord c j) : S.chartScaledHenselization c M) : E) = S.residueEvalInv (c.monomial j) :=
  coe_toSubalgebraOrZero (chartMonomialCoord_mem_towerRing hS hP.c1L7 hc j)

theorem exists_laurentMonomial_eq_X_of_mem_lat (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) (hc : c.IsTowerChart) {γ : ℝ} (hγ : γ ∈ c.lattice) :
    ∃ b : Fin S.frame.valueRank → ℤ, (towerChartOfRationalType S D c M eps mp qx nexp rh je e P).laurentMonomial b = S.liftedMonomial γ := by
  obtain ⟨n, hn⟩ := exists_eq_sum_zsmul_gam_of_mem_Lat c.toBaseChart hγ
  refine ⟨n, ?_⟩
  have hF := hS.frame_standard.2
  show ∏ j, ((toSubalgebraOrZero (S.chartScaledHenselization c M) (S.chartMonomialCoord c j) : S.chartScaledHenselization c M) : E) ^ n j = S.liftedMonomial γ
  simp_rw [coe_toSubalgebraOrZero_chartMonomialCoord (c := c) (M := M) hS hP hc]
  rw [← up_prod_zpow hS hP.b2L1 Finset.univ (fun j => c.monomial j) n
      (fun j => CodimOne.CurvesInputs.chart_coord_mem_Ka_of_chartRingsRegularHenselisation_of_isStdRg hS hP.c1L7 hc (.inl j)), ← xpow_sum_zsmul_gam hF hc.isBaseChart, ← hn]
  rfl

theorem xpow_neg_mul_xpow (hS : S.IsStandardRings) {γ : ℝ} (hγ : γ ∈ divisibleValueGroup S.residueField) :
    S.frame.valuePow (-γ) * S.frame.valuePow γ = 1 := by
  have hF := hS.frame_standard.2
  rw [← hF.valuePow_add _ (neg_mem hγ) _ hγ, neg_add_cancel, Curves.Local.Derivations.xpow_zero hF]

theorem isUnitMulLaurentMonomial_up_of_monoUnit (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) (hc : c.IsTowerChart) {j : ℕ} (hj : j ≤ S.extendedTower.numBlocks) {γ : ℝ} {h : Ω}
    (hK : h ∈ algClosureInCompletion S.residueField) (hmu : c.IsMonomialTimesUnit j γ h) :
    (towerChartOfRationalType S D c M eps mp qx nexp rh je e P).IsUnitMulLaurentMonomial (S.residueEvalInv h) := by
  obtain ⟨h0, hγ, hm1, hm2, -⟩ := hmu
  have hF := hS.frame_standard.2
  have h1 := hP.b2L1
  have hγG : γ ∈ divisibleValueGroup S.residueField := RuleLists.mem_divisibleValueGroup_of_mem_Lat hc hγ
  have hxmK : S.frame.valuePow (-γ) ∈ algClosureInCompletion S.residueField := hF.valuePow_mem _ (neg_mem hγG)
  have hxpK : S.frame.valuePow γ ∈ algClosureInCompletion S.residueField := hF.valuePow_mem _ hγG
  have hw : S.residueEvalInv (S.frame.valuePow (-γ) * h) ∈ S.chartScaledHenselization c M := CodimOne.CurvesInputs.up_mem_R_of_mem_chartRing_of_coefficientFieldLifts_of_isStdRg hS hP.c1L7 hc h1 hj hm1 M
  have hwi : S.residueEvalInv (S.frame.valuePow γ * h⁻¹) ∈ S.chartScaledHenselization c M := CodimOne.CurvesInputs.up_mem_R_of_mem_chartRing_of_coefficientFieldLifts_of_isStdRg hS hP.c1L7 hc h1 hj hm2 M
  have hxx := xpow_neg_mul_xpow hS hγG
  have hww : S.residueEvalInv (S.frame.valuePow (-γ) * h) * S.residueEvalInv (S.frame.valuePow γ * h⁻¹) = 1 := by
    rw [← up_mul_of_toIsStandardRings hS h1 (mul_mem hxmK hK) (mul_mem hxpK (inv_mem hK))]
    rw [show S.frame.valuePow (-γ) * h * (S.frame.valuePow γ * h⁻¹) = (S.frame.valuePow (-γ) * S.frame.valuePow γ) * (h * h⁻¹) by ring, hxx,
      mul_inv_cancel₀ h0, one_mul, up_one_of_toIsStandardRings hS h1]
  obtain ⟨b, hb⟩ := exists_laurentMonomial_eq_X_of_mem_lat (D := D) (eps := eps) (mp := mp) (qx := qx) (nexp := nexp) (rh := rh) (je := je)
    (e := e) (P := P) hS hP hc hγ
  refine ⟨⟨_, hw⟩, IsUnit.of_mul_eq_one (⟨_, hwi⟩ : S.chartScaledHenselization c M) (Subtype.ext hww), b, ?_⟩
  rw [hb]
  show S.residueEvalInv h = S.residueEvalInv (S.frame.valuePow (-γ) * h) * S.residueEvalInv (S.frame.valuePow γ)
  rw [← up_mul_of_toIsStandardRings hS h1 (mul_mem hxmK hK) hxpK,
    show S.frame.valuePow (-γ) * h * S.frame.valuePow γ = (S.frame.valuePow (-γ) * S.frame.valuePow γ) * h by ring, hxx, one_mul]

theorem memLocalizationAwayXPrime_up_of_mem_rx (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) (hc : c.IsTowerChart) {j : ℕ} (hj : j ≤ S.extendedTower.numBlocks) {h : Ω}
    (hK : h ∈ algClosureInCompletion S.residueField) (hx : h ∈ c.ringLocalizedMonomial j) :
    (towerChartOfRationalType S D c M eps mp qx nexp rh je e P).MemLocalizationAwayXPrime (S.residueEvalInv h) := by
  obtain ⟨n, hn⟩ := hx
  have h1 := hP.b2L1
  have hxK : ∀ i, c.monomial i ∈ algClosureInCompletion S.residueField := fun i => CodimOne.CurvesInputs.chart_coord_mem_Ka_of_chartRingsRegularHenselisation_of_isStdRg hS hP.c1L7 hc (.inl i)
  have hprodK : c.monomialProd ∈ algClosureInCompletion S.residueField := prod_mem fun i _ => hxK i
  have hprod : S.residueEvalInv c.monomialProd = ∏ i, S.residueEvalInv (c.monomial i) := by
    have := up_prod_zpow hS h1 Finset.univ (fun i => c.monomial i) (fun _ => 1) (fun i => hxK i)
    simpa [TowerChart.monomialProd] using this
  refine ⟨n, ?_⟩
  show (∏ j, ((toSubalgebraOrZero (S.chartScaledHenselization c M) (S.chartMonomialCoord c j) : S.chartScaledHenselization c M) : E)) ^ n * S.residueEvalInv h ∈ S.chartScaledHenselization c M
  simp_rw [coe_toSubalgebraOrZero_chartMonomialCoord (c := c) (M := M) hS hP hc]
  rw [← hprod, ← up_pow_of_coefficientFieldLifts_of_isStdRg h1 hS hprodK, ← up_mul_of_toIsStandardRings hS h1 (pow_mem hprodK n) hK]
  exact CodimOne.CurvesInputs.up_mem_R_of_mem_chartRing_of_coefficientFieldLifts_of_isStdRg hS hP.c1L7 hc h1 hj hn M

theorem up_div_X_mem_or_X_div_up_mem (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) (hc : c.IsTowerChart) {j : ℕ} (hj : j ≤ S.extendedTower.numBlocks) {γ ρ : ℝ} {d : Ω}
    (hK : d ∈ algClosureInCompletion S.residueField) (hmu : c.IsMonomialTimesUnit j γ d) (hρ : ρ ∈ c.lattice) (hE : IsChartExponent S c |γ - ρ|) :
    S.residueEvalInv d / S.liftedMonomial ρ ∈ S.chartScaledHenselization c M ∨ S.liftedMonomial ρ / S.residueEvalInv d ∈ S.chartScaledHenselization c M := by
  obtain ⟨h0, hγ, hm1, hm2, -⟩ := hmu
  have hF := hS.frame_standard.2
  have h1 := hP.b2L1
  have hγG : γ ∈ divisibleValueGroup S.residueField := RuleLists.mem_divisibleValueGroup_of_mem_Lat hc hγ
  have hρG : ρ ∈ divisibleValueGroup S.residueField := RuleLists.mem_divisibleValueGroup_of_mem_Lat hc hρ
  have hxmK : S.frame.valuePow (-γ) ∈ algClosureInCompletion S.residueField := hF.valuePow_mem _ (neg_mem hγG)
  have hxpK : S.frame.valuePow γ ∈ algClosureInCompletion S.residueField := hF.valuePow_mem _ hγG
  have hxx := xpow_neg_mul_xpow hS hγG
  have hXρ : S.liftedMonomial ρ ≠ 0 := RuleLists.X_ne_zero_of_mem_divisibleValueGroup hS h1 hρG
  have hud : S.residueEvalInv d ≠ 0 := CodimOne.CurvesInputs.up_ne_zero_of_coefficientFieldLifts_of_isStdRg h1 hS hK h0
  rcases le_or_gt 0 (γ - ρ) with hN | hN
  · left
    rw [abs_of_nonneg hN] at hE
    have hmem : S.residueEvalInv (S.frame.valuePow (-γ) * d) * S.liftedMonomial (γ - ρ) ∈ S.chartScaledHenselization c M :=
      (S.chartScaledHenselization c M).mul_mem (CodimOne.CurvesInputs.up_mem_R_of_mem_chartRing_of_coefficientFieldLifts_of_isStdRg hS hP.c1L7 hc h1 hj hm1 M) (CodimOne.CurvesInputs.X_mem_R_of_xpow_mem_chartRing_of_coefficientFieldLifts_of_isStdRg hS hP.c1L7 hc h1 hE.2 M)
    convert hmem using 1
    rw [div_eq_iff hXρ, mul_assoc, ← RuleLists.X_add_of_mem_divisibleValueGroup hS h1 (sub_mem hγG hρG) hρG, sub_add_cancel]
    show S.residueEvalInv d = S.residueEvalInv (S.frame.valuePow (-γ) * d) * S.residueEvalInv (S.frame.valuePow γ)
    rw [← up_mul_of_toIsStandardRings hS h1 (mul_mem hxmK hK) hxpK,
      show S.frame.valuePow (-γ) * d * S.frame.valuePow γ = (S.frame.valuePow (-γ) * S.frame.valuePow γ) * d by ring, hxx, one_mul]
  · right
    rw [abs_of_neg hN, neg_sub] at hE
    have hmem : S.residueEvalInv (S.frame.valuePow γ * d⁻¹) * S.liftedMonomial (ρ - γ) ∈ S.chartScaledHenselization c M :=
      (S.chartScaledHenselization c M).mul_mem (CodimOne.CurvesInputs.up_mem_R_of_mem_chartRing_of_coefficientFieldLifts_of_isStdRg hS hP.c1L7 hc h1 hj hm2 M) (CodimOne.CurvesInputs.X_mem_R_of_xpow_mem_chartRing_of_coefficientFieldLifts_of_isStdRg hS hP.c1L7 hc h1 hE.2 M)
    convert hmem using 1
    rw [div_eq_iff hud]
    have e1 : S.residueEvalInv (S.frame.valuePow γ * d⁻¹) * S.residueEvalInv d = S.liftedMonomial γ := by
      rw [← up_mul_of_toIsStandardRings hS h1 (mul_mem hxpK (inv_mem hK)) hK, mul_assoc, inv_mul_cancel₀ h0, mul_one]; rfl
    rw [mul_right_comm, e1, ← RuleLists.X_add_of_mem_divisibleValueGroup hS h1 hγG (sub_mem hρG hγG), add_sub_cancel]

theorem up_u_mul_X_eq_ly_sub_up_a (hS : S.IsStandardRings) (hP : HasSettingValuationFacts S) (hc : c.IsTowerChart) (q : S.extendedTower.Index) :
    S.residueEvalInv (c.normalizedCoord q) * S.liftedMonomial (c.radius q) = S.towerCoordLift q - S.residueEvalInv (c.center q) := by
  have hF := hS.frame_standard.2
  have h1 := hP.b2L1
  have hρG : c.radius q ∈ divisibleValueGroup S.residueField := RuleLists.mem_divisibleValueGroup_of_mem_Lat hc (hc.radius_mem_lattice q)
  have hyK : S.extendedTower.elemAt q ∈ algClosureInCompletion S.residueField :=
    Foliation.Curves.LocalToGlobal.StrictHenselianSetting.mem_algClosureInCompletion_of_mem_residueField (Foliation.Curves.LocalToGlobal.StrictHenselianSetting.residueCoord_mem_residueField_of_isStandardRings hS h1 (.inr (.inr q)))
  have haK : c.center q ∈ algClosureInCompletion S.residueField := Foliation.Curves.LocalToGlobal.StrictHenselianSetting.center_mem_algClosureInCompletion_of_isTowerChart_of_isStandardRings hS h1 hc q
  have hxK : S.frame.valuePow (c.radius q) ∈ algClosureInCompletion S.residueField := hF.valuePow_mem _ hρG
  have hx0 : S.frame.valuePow (c.radius q) ≠ 0 := hF.valuePow_ne_zero _ hρG
  have huK : c.normalizedCoord q ∈ algClosureInCompletion S.residueField := div_mem (sub_mem hyK haK) hxK
  show S.residueEvalInv (c.normalizedCoord q) * S.residueEvalInv (S.frame.valuePow (c.radius q)) = _
  rw [← up_mul_of_toIsStandardRings hS h1 huK hxK, show c.normalizedCoord q * S.frame.valuePow (c.radius q) = S.extendedTower.elemAt q - c.center q from div_mul_cancel₀ _ hx0,
    CodimOne.CurvesInputs.up_sub_of_coefficientFieldLifts_of_isStdRg h1 hS hyK haK]
  congr 1
  exact Foliation.Curves.LocalToGlobal.StrictHenselianSetting.residueEvalInv_residueCoord_of_isStandardRings hS h1 (.inr (.inr q))

end Foliation.AllRanks.Local.TowerCharts
