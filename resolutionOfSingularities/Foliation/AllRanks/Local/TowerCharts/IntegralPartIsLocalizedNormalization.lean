import Foliation.AllRanks.Local.TowerCharts.RationalChartFractionHyp

universe u

namespace Foliation.AllRanks.Local.TowerCharts

open Statement.RationalCharts IsLocalRing

section

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E} {n ρ : ℕ} {C : RationalChart D}

theorem tt_mem_rationalChartCoordSet (j : Fin C.d) : C.transcendenceBasis j ∈ (rationalChartCoordSet C : Set E) := by
  classical
  simp only [rationalChartCoordSet, Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  exact Or.inl ⟨j, rfl⟩

theorem vars_mem_rationalChartCoordSet (v : Fin C.r ⊕ Fin D.numBoundary ⊕ Fin C.c) : ((C.vars v : C.R) : E) ∈ (rationalChartCoordSet C : Set E) := by
  classical
  simp only [rationalChartCoordSet, Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  exact Or.inr ⟨v, rfl⟩

theorem mem_S_of_mem_rationalChartCoordSet [CharZero k] (hV : D.IsValidWithoutGoodOrDensity n ρ) (hR : C.IsOfRationalType) {c : E} (hc : c ∈ (rationalChartCoordSet C : Set E)) :
    c ∈ C.S := by
  classical
  simp only [rationalChartCoordSet, Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ] at hc
  rcases hc with ⟨j, rfl⟩ | ⟨v, rfl⟩
  · exact ⟨tt_mem_R hR.1 j, tt_mem_Ktil hV hR j⟩
  · exact vars_mem_S hR.2.1 hR.2.2.1 v

theorem adjoin_rationalChartCoordSet_le_S [CharZero k] (hV : D.IsValidWithoutGoodOrDensity n ρ) (hR : C.IsOfRationalType) :
    Algebra.adjoin k (rationalChartCoordSet C : Set E) ≤ C.S :=
  Algebra.adjoin_le (fun c hc => mem_S_of_mem_rationalChartCoordSet hV hR hc)

theorem adjoin_tt_le_coeffField (hCh : C.IsChart) : Algebra.adjoin k (Set.range C.transcendenceBasis) ≤ C.κ.toSubalgebra :=
  Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact hCh.transcendenceBasis_mem j)

theorem adjoin_tt_le_adjoin_rationalChartCoordSet : Algebra.adjoin k (Set.range C.transcendenceBasis) ≤ Algebra.adjoin k (rationalChartCoordSet C : Set E) :=
  Algebra.adjoin_mono (by rintro _ ⟨j, rfl⟩; exact tt_mem_rationalChartCoordSet j)

def localizedCoordinateAlgebra [CharZero k] (hV : D.IsValidWithoutGoodOrDensity n ρ) (hR : C.IsOfRationalType) : Subalgebra k E where
  carrier := {z | ∃ a ∈ Algebra.adjoin k (rationalChartCoordSet C : Set E), ∃ b ∈ Algebra.adjoin k (rationalChartCoordSet C : Set E), b ≠ 0 ∧
      ¬ Statement.CompleteModels.IsNonunitIn (C.S : Set E) b ∧ z = a / b}
  mul_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hb0, hbn, rfl⟩ ⟨c, hc, d, hd, hd0, hdn, rfl⟩
    simp only [Statement.CompleteModels.IsNonunitIn, not_or, not_not] at hbn hdn
    refine ⟨a * c, Subalgebra.mul_mem _ ha hc, b * d, Subalgebra.mul_mem _ hb hd, mul_ne_zero hb0 hd0, ?_, ?_⟩
    · simp only [Statement.CompleteModels.IsNonunitIn, not_or, not_not]
      exact ⟨mul_ne_zero hb0 hd0, by rw [mul_inv]; exact C.S.mul_mem hbn.2 hdn.2⟩
    · rw [mul_div_mul_comm]
  add_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hb0, hbn, rfl⟩ ⟨c, hc, d, hd, hd0, hdn, rfl⟩
    simp only [Statement.CompleteModels.IsNonunitIn, not_or, not_not] at hbn hdn
    refine ⟨a * d + b * c, Subalgebra.add_mem _ (Subalgebra.mul_mem _ ha hd) (Subalgebra.mul_mem _ hb hc), b * d,
      Subalgebra.mul_mem _ hb hd, mul_ne_zero hb0 hd0, ?_, ?_⟩
    · simp only [Statement.CompleteModels.IsNonunitIn, not_or, not_not]
      exact ⟨mul_ne_zero hb0 hd0, by rw [mul_inv]; exact C.S.mul_mem hbn.2 hdn.2⟩
    · field_simp
  algebraMap_mem' c := by
    refine ⟨algebraMap k E c, Subalgebra.algebraMap_mem _ c, 1, Subalgebra.one_mem _, one_ne_zero, ?_, by simp⟩
    simp [Statement.CompleteModels.IsNonunitIn, C.S.one_mem]

def coordinateFractionsOverTt : Subalgebra k E where
  carrier := {z | ∃ c ∈ Algebra.adjoin k (rationalChartCoordSet C : Set E), ∃ d ∈ Algebra.adjoin k (Set.range C.transcendenceBasis), d ≠ 0 ∧ z = c / d}
  mul_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
    exact ⟨a * c, Subalgebra.mul_mem _ ha hc, b * d, Subalgebra.mul_mem _ hb hd, mul_ne_zero hb0 hd0,
      by rw [mul_div_mul_comm]⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
    refine ⟨a * d + b * c, Subalgebra.add_mem _ (Subalgebra.mul_mem _ ha (adjoin_tt_le_adjoin_rationalChartCoordSet hd))
      (Subalgebra.mul_mem _ (adjoin_tt_le_adjoin_rationalChartCoordSet hb) hc), b * d, Subalgebra.mul_mem _ hb hd, mul_ne_zero hb0 hd0, ?_⟩
    field_simp
  algebraMap_mem' c := ⟨algebraMap k E c, Subalgebra.algebraMap_mem _ c, 1, Subalgebra.one_mem _, one_ne_zero,
    by simp⟩

theorem adjoin_tt_vars_le_coordinateFractionsOverTt : Algebra.adjoin k ((IntermediateField.adjoin k (Set.range C.transcendenceBasis) : Set E) ∪
    Set.range (fun v => ((C.vars v : C.R) : E))) ≤ coordinateFractionsOverTt (C := C) := by
  refine Algebra.adjoin_le ?_
  rintro z (hz | ⟨v, rfl⟩)
  · obtain ⟨r', hr, s', hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hz
    by_cases hs0 : s' = 0
    · rw [hs0, div_zero]; exact (coordinateFractionsOverTt (C := C)).zero_mem
    · exact ⟨r', adjoin_tt_le_adjoin_rationalChartCoordSet hr, s', hs, hs0, rfl⟩
  · exact ⟨_, Algebra.subset_adjoin (vars_mem_rationalChartCoordSet v), 1, Subalgebra.one_mem _, one_ne_zero, (div_one _).symm⟩

theorem adjoin_tt_vars_le_R (hCh : C.IsChart) : Algebra.adjoin k ((IntermediateField.adjoin k (Set.range C.transcendenceBasis) : Set E) ∪
    Set.range (fun v => ((C.vars v : C.R) : E))) ≤ C.R := by
  refine Algebra.adjoin_le ?_
  rintro z (hz | ⟨v, rfl⟩)
  · have hle : IntermediateField.adjoin k (Set.range C.transcendenceBasis) ≤ C.κ :=
      IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨j, rfl⟩; exact hCh.transcendenceBasis_mem j)
    exact hCh.isHenselizationAtOrigin.1 _ (hle hz)
  · exact (C.vars v).2

theorem inv_mem_R_of_mem_adjoin_tt (hCh : C.IsChart) {d : E} (hd : d ∈ Algebra.adjoin k (Set.range C.transcendenceBasis)) : d⁻¹ ∈ C.R :=
  hCh.isHenselizationAtOrigin.1 _ (C.κ.inv_mem (adjoin_tt_le_coeffField hCh hd))

theorem isUnit_of_not_mem_maximalIdealSet {z : E} (hz : z ∈ C.R) (h : z ∉ C.maximalIdealSet) : IsUnit (⟨z, hz⟩ : C.R) := by
  by_contra hnu; exact h ⟨hz, hnu⟩

theorem inv_mem_R_of_isUnit {z : E} (hz : z ∈ C.R) (hu : IsUnit (⟨z, hz⟩ : C.R)) : z⁻¹ ∈ C.R := by
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have hvE : z * (v : E) = 1 := congrArg Subtype.val hv
  rw [← eq_inv_of_mul_eq_one_right hvE]; exact v.2

theorem polynomialLocalRing_le_localizedCoordinateAlgebra [CharZero k] (hV : D.IsValidWithoutGoodOrDensity n ρ) (hR : C.IsOfRationalType) : C.polynomialLocalRing ≤ localizedCoordinateAlgebra hV hR := by
  have hCh := hR.1
  refine Algebra.adjoin_le ?_
  rintro z ⟨a, ha, b, hb, hbm, rfl⟩
  have hbR : b ∈ C.R := adjoin_tt_vars_le_R hCh hb
  have hbu := isUnit_of_not_mem_maximalIdealSet hbR hbm
  have hbinv : b⁻¹ ∈ C.R := inv_mem_R_of_isUnit hbR hbu
  have hb0 : b ≠ 0 := by rintro rfl; exact hbu.ne_zero rfl
  obtain ⟨c1, hc1, d1, hd1, hd10, rfl⟩ := adjoin_tt_vars_le_coordinateFractionsOverTt ha
  obtain ⟨c2, hc2, d2, hd2, hd20, hbe⟩ := adjoin_tt_vars_le_coordinateFractionsOverTt hb
  have hc20 : c2 ≠ 0 := by rintro rfl; rw [zero_div] at hbe; exact hb0 hbe
  refine ⟨c1 * d2, Subalgebra.mul_mem _ hc1 (adjoin_tt_le_adjoin_rationalChartCoordSet hd2), c2 * d1,
    Subalgebra.mul_mem _ hc2 (adjoin_tt_le_adjoin_rationalChartCoordSet hd1), mul_ne_zero hc20 hd10, ?_, ?_⟩
  · simp only [Statement.CompleteModels.IsNonunitIn, not_or, not_not]
    refine ⟨mul_ne_zero hc20 hd10, ?_, ?_⟩
    ·
      have : (c2 * d1)⁻¹ = b⁻¹ * d2⁻¹ * d1⁻¹ := by rw [hbe]; field_simp
      rw [this]
      exact C.R.mul_mem (C.R.mul_mem hbinv (inv_mem_R_of_mem_adjoin_tt hCh hd2)) (inv_mem_R_of_mem_adjoin_tt hCh hd1)
    · exact C.chartGaloisExtension.inv_mem (adjoin_rationalChartCoordSet_le_S hV hR (Subalgebra.mul_mem _ hc2 (adjoin_tt_le_adjoin_rationalChartCoordSet hd1))).2
  · rw [hbe]; field_simp

theorem localizedCoordinateAlgebra_le_S [CharZero k] (hV : D.IsValidWithoutGoodOrDensity n ρ) (hR : C.IsOfRationalType) : localizedCoordinateAlgebra hV hR ≤ C.S := by
  rintro _ ⟨a, ha, b, hb, hb0, hbn, rfl⟩
  simp only [Statement.CompleteModels.IsNonunitIn, not_or, not_not] at hbn
  rw [div_eq_mul_inv]
  exact C.S.mul_mem (adjoin_rationalChartCoordSet_le_S hV hR ha) hbn.2

theorem mem_S_of_monic_root [CharZero k] (hV : D.IsValidWithoutGoodOrDensity n ρ) (hR : C.IsOfRationalType) {x : E} (hx : x ∈ C.chartGaloisExtension)
    {p : Polynomial E} (hpm : p.Monic) (hpc : ∀ j, p.coeff j ∈ C.S) (hp0 : p.eval x = 0) : x ∈ C.S := by
  haveI := isIntegrallyClosed_S hV hR
  have hl : p ∈ Polynomial.lifts (algebraMap C.S E) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro j; exact ⟨⟨_, hpc j⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hpm
  have hint : IsIntegral C.S x := ⟨q, hqm, by rw [← Polynomial.eval_map, hq]; exact hp0⟩
  exact Curves.LocalToGlobal.mem_of_isIntegral_of_isIntegrallyClosed C.S (exists_div_S_of_mem_Ktil hV hR x hx) hint

theorem mem_S_of_mem_integralOverCoordLocalization [CharZero k] (hV : D.IsValidWithoutGoodOrDensity n ρ) (hR : C.IsOfRationalType) {x : E}
    (hx : x ∈ Curves.LocalToGlobal.integralOverCoordLocalization C.S C.chartGaloisExtension (rationalChartCoordSet C)) : x ∈ C.S := by
  obtain ⟨hxK, p, hpm, hpc, hp0⟩ := hx
  exact mem_S_of_monic_root hV hR hxK hpm (fun j => localizedCoordinateAlgebra_le_S hV hR (hpc j)) hp0

theorem mem_R_of_mem_integralClosure_polynomialLocalRing_Ktil [CharZero k] (hV : D.IsValidWithoutGoodOrDensity n ρ) (hR : C.IsOfRationalType) {x : E}
    (hx : x ∈ ((integralClosure C.polynomialLocalRing E).restrictScalars k ⊓ (C.chartGaloisExtension.restrictScalars k).toSubalgebra)) :
    x ∈ C.R := by
  obtain ⟨hxi, hxK⟩ := hx
  have hCh := hR.1
  haveI := isIntegrallyClosed_R hCh.isHenselizationAtOrigin
  have hPR : C.polynomialLocalRing ≤ C.R := fun z hz => adjoin_rationalChartCoordSet_le_S hV hR |> fun _ => (S_le_R (C := C))
    (localizedCoordinateAlgebra_le_S hV hR (polynomialLocalRing_le_localizedCoordinateAlgebra hV hR hz))
  have hxR : IsIntegral C.R x := isIntegral_of_subalgebra_le hPR hxi
  obtain ⟨hCh, hA, hB, -, hS4⟩ := hR
  exact Curves.LocalToGlobal.mem_of_isIntegral_of_isIntegrallyClosed C.R (exists_div_R_of_mem_chartGaloisExtension hV hCh hA hB hS4 x hxK) hxR

theorem mem_integralOverCoordLocalization_of_mem_integralClosure_polynomialLocalRing_Ktil [CharZero k] (hV : D.IsValidWithoutGoodOrDensity n ρ) (hR : C.IsOfRationalType) {x : E}
    (hx : x ∈ ((integralClosure C.polynomialLocalRing E).restrictScalars k ⊓ (C.chartGaloisExtension.restrictScalars k).toSubalgebra)) :
    x ∈ Curves.LocalToGlobal.integralOverCoordLocalization C.S C.chartGaloisExtension (rationalChartCoordSet C) := by
  obtain ⟨⟨p, hpm, hp0⟩, hxK⟩ := hx
  refine ⟨hxK, p.map (algebraMap C.polynomialLocalRing E), hpm.map _, fun j => ?_, ?_⟩
  · rw [Polynomial.coeff_map]; exact polynomialLocalRing_le_localizedCoordinateAlgebra hV hR (p.coeff j).2
  · rw [Polynomial.eval_map]; exact hp0

def integralClosureFractionsByUnits [CharZero k] (hV : D.IsValidWithoutGoodOrDensity n ρ) (hR : C.IsOfRationalType) : Subalgebra k E where
  carrier := {z | ∃ a ∈ ((integralClosure C.polynomialLocalRing E).restrictScalars k ⊓ (C.chartGaloisExtension.restrictScalars k).toSubalgebra),
    ∃ b ∈ ((integralClosure C.polynomialLocalRing E).restrictScalars k ⊓ (C.chartGaloisExtension.restrictScalars k).toSubalgebra),
      b ∉ C.maximalIdealSet ∧ z = a / b}
  mul_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hbm, rfl⟩ ⟨c, hc, d, hd, hdm, rfl⟩
    refine ⟨a * c, Subalgebra.mul_mem _ ha hc, b * d, Subalgebra.mul_mem _ hb hd, ?_, by rw [mul_div_mul_comm]⟩
    rintro ⟨hbdR, hnu⟩
    exact hnu ((isUnit_of_not_mem_maximalIdealSet (mem_R_of_mem_integralClosure_polynomialLocalRing_Ktil hV hR hb) hbm).mul (isUnit_of_not_mem_maximalIdealSet (mem_R_of_mem_integralClosure_polynomialLocalRing_Ktil hV hR hd) hdm))
  add_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hbm, rfl⟩ ⟨c, hc, d, hd, hdm, rfl⟩
    have hbu := isUnit_of_not_mem_maximalIdealSet (mem_R_of_mem_integralClosure_polynomialLocalRing_Ktil hV hR hb) hbm
    have hdu := isUnit_of_not_mem_maximalIdealSet (mem_R_of_mem_integralClosure_polynomialLocalRing_Ktil hV hR hd) hdm
    have hb0 : b ≠ 0 := by rintro rfl; exact hbu.ne_zero rfl
    have hd0 : d ≠ 0 := by rintro rfl; exact hdu.ne_zero rfl
    refine ⟨a * d + b * c, Subalgebra.add_mem _ (Subalgebra.mul_mem _ ha hd) (Subalgebra.mul_mem _ hb hc), b * d,
      Subalgebra.mul_mem _ hb hd, ?_, by field_simp⟩
    rintro ⟨hbdR, hnu⟩
    exact hnu (hbu.mul hdu)
  algebraMap_mem' c := by
    refine ⟨algebraMap k E c, Subalgebra.algebraMap_mem _ c, 1, Subalgebra.one_mem _, ?_, by simp⟩
    rintro ⟨h1, hnu⟩
    exact hnu (by have e : (⟨1, h1⟩ : C.R) = 1 := rfl; rw [e]; exact isUnit_one)

end

open TowerCharts in

theorem eqFractionsIntegralOverCoordsOfConcl2 : EqFractionsIntegralOverCoordsOfConcl2.{u} := by
  intro k Ω E _ _ _ _ _ _ _ D n ρ C hV hR h2
  have hSeq := h2.1
  ext z
  constructor
  · intro hz
    have hz' : z ∈ RationalChart.localizationAway ((integralClosure C.polynomialLocalRing E).restrictScalars k ⊓
        (C.chartGaloisExtension.restrictScalars k).toSubalgebra) C.maximalIdealSet := by rw [← hSeq]; exact hz
    have hle : RationalChart.localizationAway ((integralClosure C.polynomialLocalRing E).restrictScalars k ⊓
        (C.chartGaloisExtension.restrictScalars k).toSubalgebra) C.maximalIdealSet ≤ integralClosureFractionsByUnits hV hR :=
      Algebra.adjoin_le (fun w hw => hw)
    obtain ⟨a, ha, b, hb, hbm, rfl⟩ := hle hz'
    have hbR := mem_R_of_mem_integralClosure_polynomialLocalRing_Ktil hV hR hb
    have hbu := isUnit_of_not_mem_maximalIdealSet hbR hbm
    have hb0 : b ≠ 0 := by rintro rfl; exact hbu.ne_zero rfl
    refine ⟨a, mem_integralOverCoordLocalization_of_mem_integralClosure_polynomialLocalRing_Ktil hV hR ha, b, mem_integralOverCoordLocalization_of_mem_integralClosure_polynomialLocalRing_Ktil hV hR hb, hb0, ?_, rfl⟩
    simp only [Statement.CompleteModels.IsNonunitIn, not_or, not_not]
    exact ⟨hb0, inv_mem_S_of_isUnit_R ⟨hbR, hb.2⟩ hbu⟩
  · rintro ⟨a, ha, b, hb, -, hbn, rfl⟩
    simp only [Statement.CompleteModels.IsNonunitIn, not_or, not_not] at hbn
    rw [div_eq_mul_inv]
    exact C.S.mul_mem (mem_S_of_mem_integralOverCoordLocalization hV hR ha) hbn.2

end Foliation.AllRanks.Local.TowerCharts
