import Foliation.AllRanks.Local.Slicing.DerivationAndFlowOnCompletion
import Foliation.CodimOne.PowerSeries.OrderFiltration

universe u

open IsLocalRing MvPowerSeries Foliation.Statement.RationalCharts Foliation.AllRanks.Local.Slicing Foliation.CodimOne.Local

namespace Foliation.AllRanks.Local.Slicing

section Gen

theorem coeff_renameSome {W : Type} [Fintype W] {κ : Type*} [Field κ]
    (incl : MvPowerSeries W κ →+* MvPowerSeries (Option W) κ)
    (hX : ∀ v, incl (X v) = X (some v)) (hC : ∀ a, incl (C a) = C a) (hc : IsAdicContinuous incl)
    (f : MvPowerSeries W κ) (n : W →₀ ℕ) : coeff (n.mapDomain some) (incl f) = coeff n f := by
  classical
  have hdeg : (n.mapDomain some).degree = n.degree := by
    rw [← finsupp_sum_id_eq_degree, ← finsupp_sum_id_eq_degree, Finsupp.sum_mapDomain_index_inj (Option.some_injective _)]
  obtain ⟨M, hM⟩ := hc (n.degree + 1)
  set T := max M (n.degree + 1)
  have hpoly : ∀ Pl : MvPolynomial W κ, incl (Pl : MvPowerSeries W κ) =
      ((MvPolynomial.rename some Pl : MvPolynomial (Option W) κ) : MvPowerSeries (Option W) κ) := by
    intro Pl
    induction Pl using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.coe_C, hC, MvPolynomial.rename_C, MvPolynomial.coe_C]
    | add p q hp hq => rw [MvPolynomial.coe_add, map_add, hp, hq, map_add, MvPolynomial.coe_add]
    | mul_X p v hp => rw [MvPolynomial.coe_mul, map_mul, hp, MvPolynomial.coe_X, hX, map_mul,
        MvPolynomial.rename_X, MvPolynomial.coe_mul, MvPolynomial.coe_X]
  have h1 : f - (truncTotal T f : MvPowerSeries W κ) ∈ CodimOne.Local.powerSeriesMaximalIdeal W κ ^ M := by
    have := CodimOne.PowerSeries.sub_truncTotal_mem_pow T f
    rw [CodimOne.PowerSeries.maximalIdeal_eq_span_X] at this
    exact Ideal.pow_le_pow_right (le_max_left _ _) this
  have h2 := hM _ h1
  rw [map_sub, hpoly] at h2
  have h3 := (mem_varsIdeal_pow_iff (n.degree + 1) _).mp h2 (n.mapDomain some) (by rw [hdeg]; omega)
  rw [map_sub, sub_eq_zero, MvPolynomial.coeff_coe,
    MvPolynomial.coeff_rename_mapDomain some (Option.some_injective _)] at h3
  rw [h3, coeff_truncTotal _ (by omega)]

theorem injective_of_renameSome {W : Type} [Fintype W] {κ : Type*} [Field κ]
    (incl : MvPowerSeries W κ →+* MvPowerSeries (Option W) κ)
    (hX : ∀ v, incl (X v) = X (some v)) (hC : ∀ a, incl (C a) = C a) (hc : IsAdicContinuous incl) :
    Function.Injective incl := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  ext n
  rw [← coeff_renameSome incl hX hC hc f n, hf, map_zero, map_zero]

theorem exists_unit_monomial_factor_of_small {A : Type*} [CommRing A] {r : ℕ} (xb : Fin r → A) (W : A) (hW : IsUnit W) (bg be : Fin r → ℕ)
    (hbe : ∀ j, 1 ≤ be j) (N : ℕ) (hbg : ∀ j, bg j ≤ N) (t : A)
    (ht : t ∈ Ideal.span {∏ j, xb j ^ be j} ^ (N + 1)) :
    ∃ s ∈ Ideal.span {∏ j, xb j} ^ (N + 1 - Finset.univ.sup bg),
      (W * ∏ j, xb j ^ bg j) * (1 + s) = W * ∏ j, xb j ^ bg j + t := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at ht
  obtain ⟨a, rfl⟩ := ht
  set S := Finset.univ.sup bg with hS
  have hSN : S ≤ N := Finset.sup_le (fun j _ => hbg j)
  refine ⟨(↑hW.unit⁻¹ : A) * a * (∏ j, xb j) ^ (N + 1 - S) *
      ∏ j, xb j ^ (be j * (N + 1) - bg j - (N + 1 - S)), ?_, ?_⟩
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact ⟨(↑hW.unit⁻¹ : A) * a * ∏ j, xb j ^ (be j * (N + 1) - bg j - (N + 1 - S)), by ring⟩
  · have hexp : ∀ j, bg j + (N + 1 - S) + (be j * (N + 1) - bg j - (N + 1 - S)) = be j * (N + 1) := by
      intro j
      have h1 : N + 1 ≤ be j * (N + 1) := Nat.le_mul_of_pos_left _ (hbe j)
      have h2 : bg j ≤ S := Finset.le_sup (f := bg) (Finset.mem_univ j)
      omega
    have hprod : (∏ j, xb j ^ bg j) * (∏ j, xb j) ^ (N + 1 - S) * ∏ j, xb j ^ (be j * (N + 1) - bg j - (N + 1 - S)) =
        (∏ j, xb j ^ be j) ^ (N + 1) := by
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_pow]
      refine Finset.prod_congr rfl (fun j _ => ?_)
      rw [← pow_add, ← pow_add, hexp, ← pow_mul]
    have hu : W * (↑hW.unit⁻¹ : A) = 1 := hW.mul_val_inv
    calc (W * ∏ j, xb j ^ bg j) * (1 + (↑hW.unit⁻¹ : A) * a * (∏ j, xb j) ^ (N + 1 - S) *
          ∏ j, xb j ^ (be j * (N + 1) - bg j - (N + 1 - S)))
        = W * ∏ j, xb j ^ bg j + (W * (↑hW.unit⁻¹ : A)) * a * ((∏ j, xb j ^ bg j) * (∏ j, xb j) ^ (N + 1 - S) *
          ∏ j, xb j ^ (be j * (N + 1) - bg j - (N + 1 - S))) := by ring
      _ = _ := by rw [hu, hprod, _root_.one_mul]

end Gen

section Chart

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E} {C : RationalChart D}

open Slicing in

theorem completion_injective_of_isHenselizationAtOrigin (hH : IsHenselizationAtOrigin C.κ C.R C.vars) {cmp : C.R →+* ChartCompletion C} (hc : IsCompletionMap C cmp) :
    Function.Injective cmp := by
  obtain ⟨hk, hHL, hy, hspan, hUP⟩ := hH
  let _ : Algebra C.κ C.R := (coefficientFieldHom C hk).toAlgebra
  have : CharZero C.κ := charZero_coefficientField
  have hcom : ∀ c : C.κ, cmp (algebraMap C.κ C.R c) = algebraMap C.κ (ChartCompletion C) c := fun c => by
    show cmp (coefficientFieldHom C hk c) = _
    rw [isCompletionMap_map_coefficientFieldHom hc, mvPowerSeries_algebraMap_eq_C]
  let cmpA : C.R →ₐ[C.κ] ChartCompletion C := { cmp with commutes' := hcom }
  have hcmpA : ∀ v, cmpA (C.vars v) = X v := hc.2
  have hHA : Statement.IsHenselizationAtOrigin C.κ C.R C.vars := by
    refine ⟨hHL, hy, hspan, ?_⟩
    intro B _ _ _ b hb
    obtain ⟨ψ, hψ, huniq⟩ := hUP B b hb
    refine ⟨{ ψ with commutes' := fun c => hψ.1 c (hk c c.2) }, hψ.2, ?_⟩
    intro ψ' hψ'
    have : ψ'.toRingHom = ψ := huniq ψ'.toRingHom ⟨fun c h => by
      have e : (⟨(c : E), h⟩ : C.R) = algebraMap C.κ C.R c := Subtype.ext rfl
      rw [e]; exact ψ'.commutes c, hψ'⟩
    ext z; exact congrArg (fun g : C.R →+* B => g z) this
  exact completionMap_injective_of_isHenselizationAtOrigin C.vars hHA cmpA hcmpA

end Chart

variable (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def SliceChartParamsMemSliceField : Prop :=
  ∀ (n ρ : ℕ) (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (P : SliceChoices D) (Q : SliceLiftChoices P), Q.IsAdmissible n ρ →
    (∀ j, Q.sliceChart.transcendenceBasis j ∈ P.sliceField Q.sliceMap)

def SliceChartDegreeZeroApprox : Prop :=
  ∀ (n ρ : ℕ) (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (P : SliceChoices D) (Q : SliceLiftChoices P), Q.IsAdmissible n ρ →
    (∀ (fb gb : Q.sliceAmbient) (hfb : fb ∈ Q.sliceChart.R) (hgb : gb ∈ Q.sliceChart.R), fb ∈ P.sliceAffineRing Q.sliceMap → gb ∈ P.sliceAffineRing Q.sliceMap → gb ≠ 0 →
      Q.sliceChart.IsUnitMulMonomial gb →
      ∀ f g : E, f ∈ chartIntersectBase P.chart → g ∈ chartIntersectBase P.chart → P.sliceMapExtendByZero Q.sliceMap f = fb → P.sliceMapExtendByZero Q.sliceMap g = gb →
        (∀ N, truncatedFlow P.normalizedDerivation P.sliceElement N f / truncatedFlow P.normalizedDerivation P.sliceElement N g ∈ D.K) ∧
        (∀ (N : ℕ) (hf : truncatedFlow P.normalizedDerivation P.sliceElement N f ∈ P.chart.R) (hg : truncatedFlow P.normalizedDerivation P.sliceElement N g ∈ P.chart.R),
          Q.βb (Q.completionMap ⟨_, hf⟩) * Q.completionInclusion (Q.sliceCompletionMap ⟨gb, hgb⟩) - Q.completionInclusion (Q.sliceCompletionMap ⟨fb, hfb⟩) * Q.βb (Q.completionMap ⟨_, hg⟩) ∈
            Ideal.span {Q.completionInclusion (Q.sliceCompletionMap (sliceScaleMonomial Q.sliceChart Q.scaleExponent))} ^ (N + 1)) ∧
        ∀ (wg : Q.sliceChart.R) (bg : Fin Q.sliceChart.r → ℕ), IsUnit wg → gb = (wg : Q.sliceAmbient) * Q.sliceChart.monomial bg →
          (∀ (N : ℕ) (hg : truncatedFlow P.normalizedDerivation P.sliceElement N g ∈ P.chart.R), (∀ j, bg j ≤ N) →
            ∃ s, Q.IsBoundarySmall (N + 1 - Finset.univ.sup bg) s ∧
              Q.βb (Q.completionMap ⟨_, hg⟩) = Q.completionInclusion (Q.sliceCompletionMap ⟨gb, hgb⟩) * (1 + s)) ∧
          ∀ (wf : Q.sliceChart.R) (bf : Fin Q.sliceChart.r → ℕ), IsUnit wf → fb = (wf : Q.sliceAmbient) * Q.sliceChart.monomial bf →
            ∀ N : ℕ, (∀ j, bg j ≤ N ∧ bf j ≤ N) →
              ∃ s, Q.IsBoundarySmall (N + 1 - max (Finset.univ.sup bf) (Finset.univ.sup bg)) s ∧
                ∀ x : Q.ExtendedFractionField, Q.IsSliceFractionImage (fb / gb) x →
                  Q.IsFractionImage (truncatedFlow P.normalizedDerivation P.sliceElement N f / truncatedFlow P.normalizedDerivation P.sliceElement N g) (x * algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (1 + s)))

def SliceChartNonzeroDegreeApprox : Prop :=
  ∀ (n ρ : ℕ) (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (P : SliceChoices D) (Q : SliceLiftChoices P), Q.IsAdmissible n ρ →
    ∀ (p : Fin Q.sliceChart.c) (kb : Q.sliceAmbient) (al' : Fin D.numBoundary → ℤ), Q.sliceChart.center p = 0 → kb ∈ P.sliceField Q.sliceMap →
      Q.sliceChart.y p = kb * laurentMonomial Q.sliceBoundary al' →
      ∃ fb gb : Q.sliceAmbient, fb ∈ P.sliceScaledNormalization Q.sliceMap ∧ (∃ k₀ ∈ P.sliceField Q.sliceMap, fb = k₀ * laurentMonomial (P.sliceScaledBoundary Q.sliceMap) (Sum.elim 0 al')) ∧
        gb ∈ P.sliceAffineRing Q.sliceMap ∧ gb ≠ 0 ∧ Q.sliceChart.IsUnitMulMonomial gb ∧ fb / gb = Q.sliceChart.y p * laurentMonomial Q.unitFactor (-al') ∧
        ∀ f g : E, f ∈ scaledBoundaryNormalization P.chart P.boundaryScale → IsHomogeneousForSecondGrading P.chart P.boundaryScale (Sum.elim 0 al') f → P.sliceMapExtendByZero Q.sliceMap f = fb →
          g ∈ chartIntersectBase P.chart → P.sliceMapExtendByZero Q.sliceMap g = gb →
          ∃ (bL : Fin Q.sliceChart.r → ℤ) (D0 : ℕ), ∀ N : ℕ, D0 ≤ N →
            ∃ k₂ ∈ D.K, truncatedFlow P.normalizedDerivation P.sliceElement N f = k₂ * laurentMonomial (scaledBoundary P.chart P.boundaryScale) (Sum.elim 0 al') ∧
              IsHomogeneousOfDegree D al' (k₂ / truncatedFlow P.normalizedDerivation P.sliceElement N g * laurentMonomial D.n al') ∧
              ∃ (w s : SliceCompletionWithVariable Q.sliceChart), IsUnit w ∧ Q.IsBoundarySmall (N + 1 - D0) s ∧
                Q.IsFractionImage (k₂ / truncatedFlow P.normalizedDerivation P.sliceElement N g * laurentMonomial D.n al')
                  (algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField w * Q.completionLaurentMonomial bL *
                    algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.completionInclusion (Q.sliceCompletionMap (Q.sliceChart.u p)) + s))

theorem sliceListLift_of_parts (h0 : SliceChartParamsMemSliceField k Ω) (h1 : SliceChartDegreeZeroApprox k Ω) (h2 : SliceChartNonzeroDegreeApprox k Ω) : SliceListLifts k Ω := by
  intro n ρ E _ _ D P Q hQ
  exact ⟨h0 n ρ E D P Q hQ, h1 n ρ E D P Q hQ, h2 n ρ E D P Q hQ⟩

section Proof1

variable {k Ω : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {E : Type u} [Field E] [Algebra k E] {D : UniformizationData k Ω E} {P : SliceChoices D}

theorem mem_chartRing_inf_field_iff {z : E} : z ∈ chartIntersectBase P.chart ↔ z ∈ P.chart.R ∧ z ∈ D.K := by
  unfold chartIntersectBase; rw [Algebra.mem_inf, IntermediateField.mem_toSubalgebra]

theorem chartRing_inf_field_le_scaledBoundaryNormalization {z : E} (hz : z ∈ chartIntersectBase P.chart) : z ∈ scaledBoundaryNormalization P.chart P.boundaryScale := by
  unfold scaledBoundaryNormalization
  rw [Algebra.mem_inf]
  refine ⟨?_, ?_⟩
  · show IsIntegral (chartIntersectBase P.chart) z
    exact isIntegral_algebraMap (x := (⟨z, hz⟩ : chartIntersectBase P.chart))
  · rw [IntermediateField.mem_toSubalgebra]
    show z ∈ (IntermediateField.adjoin D.K (Set.range (scaledBoundary P.chart P.boundaryScale)))
    exact (IntermediateField.adjoin D.K _).algebraMap_mem ⟨z, (mem_chartRing_inf_field_iff.mp hz).2⟩

variable (Q : SliceLiftChoices P)

theorem psi_apply_of_mem_chartRing_inf_field (hPsi : P.IsGoodSliceChartMap Q.sliceMap Q.completionMap Q.completedDerivation Q.completedSliceElement Q.completedPoint Q.sliceChart.R Q.sliceChart.toAmbient Q.galoisTwist Q.ψ) (fR : P.chart.R)
    (hf : (fR : E) ∈ chartIntersectBase P.chart) :
    ((Q.ψ ⟨Q.sliceMap fR, Q.sliceMap.mem_range_self fR⟩ : Q.sliceChart.R) : Q.sliceAmbient) = Q.sliceMap fR := by
  have hOsh : Q.sliceMap fR ∈ P.sliceScaledNormalization Q.sliceMap := Subalgebra.mem_map.mpr ⟨fR, chartRing_inf_field_le_scaledBoundaryNormalization hf, rfl⟩
  have hOH : Q.sliceMap fR ∈ P.sliceBaseRing Q.sliceMap := Subalgebra.mem_map.mpr ⟨fR, hf, rfl⟩
  have hKH : Q.sliceMap fR ∈ P.sliceField Q.sliceMap := IntermediateField.subset_adjoin k _ hOH
  rw [hPsi.2.1 ⟨Q.sliceMap fR, Q.sliceMap.mem_range_self fR⟩ hOsh]
  exact Q.galoisTwist.commutes ⟨Q.sliceMap fR, hKH⟩

theorem sliceMapExtendByZero_apply_of_mem {z : E} (hz : z ∈ P.chart.R) : P.sliceMapExtendByZero Q.sliceMap z = Q.sliceMap ⟨z, hz⟩ := by
  unfold SliceChoices.sliceMapExtendByZero; rw [dif_pos hz]

end Proof1

variable (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem sliceChartDegreeZeroApprox : SliceChartDegreeZeroApprox k Ω := by
  intro n ρ E _ _ D P Q hQ
  obtain ⟨hP, hGG, hSl, hcmp, hVh, huth, hepsh, hHO, hMP, hVal, hConv, hRat, hGGH, h1a, h1b, h1c, hgO, hgn, hPsi,
    hψinj, hepsψ, hbe, hbeV, hcmpH, hincl, hβc, hβΦ, hβu, hepsbc, hepsbi, hepsbX, hepsbm, hepsbβ, hsmall⟩ := hQ
  obtain ⟨hS, hP1, hR1, hR1R, hComp, hSlE⟩ := hP
  have h5 := derivationAndFlowOnCompletion_holds k Ω n ρ E D P.chart P.derivation P.degree P.scalingExponent P.sliceCoordinate P.affineRing hS hP1 P.gradingLattice P.gradingExponent P.boundaryScale hR1 hR1R hComp P.sliceCoefficient P.sliceExponent hSlE
  have hphiO1 : ∀ N, ∀ f ∈ chartIntersectBase P.chart, truncatedFlow P.normalizedDerivation P.sliceElement N f ∈ chartIntersectBase P.chart := h5.2.2.1.2.2.2.1

  have hinj : Function.Injective (fun z : Q.sliceChart.R => Q.completionInclusion (Q.sliceCompletionMap z)) :=
    (injective_of_renameSome Q.completionInclusion hincl.1 hincl.2.1 hincl.2.2).comp (completion_injective_of_isHenselizationAtOrigin hRat.1.isHenselizationAtOrigin hcmpH)

  have hxb : ∀ j, Q.completionInclusion (Q.sliceCompletionMap (Q.sliceChart.monomialParam j)) = X (some (.inl j)) := fun j => by
    rw [show Q.sliceChart.monomialParam j = Q.sliceChart.vars (.inl j) from rfl, hcmpH.2, hincl.1]

  have hr : 0 < Q.sliceChart.r := by
    rcases Nat.eq_zero_or_pos Q.sliceChart.r with h0 | h0
    · exfalso
      obtain ⟨c, -, hc⟩ := hRat.2.1.2.2.2.2.2.2.1 Q.sliceValue hMP.2.2.2.2.2.2.1
      have he := hMP.2.2.2.2.2.2.2.2.1
      have : (∑ i : Fin Q.sliceChart.r, (c i : ℝ) * Q.sliceChart.valuationXPrime i) = 0 := by
        apply Finset.sum_eq_zero; intro i _; exact absurd i.2 (by omega)
      rw [hc, this] at he; exact lt_irrefl _ he
    · exact h0
  have hPPm : Q.boundaryProduct ∈ CodimOne.Local.powerSeriesMaximalIdeal (Option (ChartVars Q.sliceChart)) Q.sliceChart.κ := by
    have : Q.sliceBoundaryInCompletion ⟨0, hr⟩ ∣ Q.boundaryProduct := Finset.dvd_prod_of_mem _ (Finset.mem_univ _)
    refine Ideal.mem_of_dvd _ this ?_
    show Q.completionInclusion (Q.sliceCompletionMap (Q.sliceChart.monomialParam ⟨0, hr⟩)) ∈ _
    rw [hxb]; exact Ideal.subset_span ⟨_, rfl⟩
  have hunit1 : ∀ m, 1 ≤ m → ∀ s, Q.IsBoundarySmall m s → IsUnit (1 + s) := by
    intro m hm s hs
    have hs1 : s ∈ CodimOne.Local.powerSeriesMaximalIdeal (Option (ChartVars Q.sliceChart)) Q.sliceChart.κ := by
      have := Ideal.pow_le_pow_right hm hs
      rw [pow_one] at this
      exact (Ideal.span_singleton_le_iff_mem _).mpr hPPm this
    rw [MvPowerSeries.isUnit_iff_constantCoeff, map_add, map_one]
    have := (mem_varsIdeal_pow_iff 1 s).mp (by rw [pow_one]; exact hs1) 0 (by simp)
    rw [coeff_zero_eq_constantCoeff_apply] at this
    rw [this, add_zero]; exact isUnit_one

  have hkey : ∀ (f : E) (hfO : f ∈ chartIntersectBase P.chart) (fb : Q.sliceAmbient) (hfb : fb ∈ Q.sliceChart.R), P.sliceMapExtendByZero Q.sliceMap f = fb →
      ∀ (N : ℕ) (hf : truncatedFlow P.normalizedDerivation P.sliceElement N f ∈ P.chart.R),
        Q.βb (Q.completionMap ⟨_, hf⟩) - Q.completionInclusion (Q.sliceCompletionMap ⟨fb, hfb⟩) ∈ Ideal.span {Q.completionInclusion (Q.sliceCompletionMap (sliceScaleMonomial Q.sliceChart Q.scaleExponent))} ^ (N + 1) := by
    intro f hfO fb hfb hjf N hf
    have hfR := (mem_chartRing_inf_field_iff.mp hfO).1
    have h := hsmall N ⟨f, hfR⟩ hf
    have e : Q.ψ ⟨Q.sliceMap ⟨f, hfR⟩, Q.sliceMap.mem_range_self _⟩ = ⟨fb, hfb⟩ := by
      apply Subtype.ext
      show ((Q.ψ _ : Q.sliceChart.R) : Q.sliceAmbient) = fb
      rw [psi_apply_of_mem_chartRing_inf_field Q hPsi ⟨f, hfR⟩ hfO, ← hjf, sliceMapExtendByZero_apply_of_mem Q hfR]
    rw [e] at h; exact h

  have hfac : ∀ (f : E) (hfO : f ∈ chartIntersectBase P.chart) (fb : Q.sliceAmbient) (hfb : fb ∈ Q.sliceChart.R), P.sliceMapExtendByZero Q.sliceMap f = fb →
      ∀ (wf : Q.sliceChart.R) (bf : Fin Q.sliceChart.r → ℕ), IsUnit wf → fb = (wf : Q.sliceAmbient) * Q.sliceChart.monomial bf →
      ∀ (N : ℕ) (hf : truncatedFlow P.normalizedDerivation P.sliceElement N f ∈ P.chart.R), (∀ j, bf j ≤ N) →
        ∃ s, Q.IsBoundarySmall (N + 1 - Finset.univ.sup bf) s ∧
          Q.βb (Q.completionMap ⟨_, hf⟩) = Q.completionInclusion (Q.sliceCompletionMap ⟨fb, hfb⟩) * (1 + s) := by
    intro f hfO fb hfb hjf wf bf hwf hfbeq N hf hbf
    have hsm := hkey f hfO fb hfb hjf N hf
    have hF : Q.completionInclusion (Q.sliceCompletionMap ⟨fb, hfb⟩) = Q.completionInclusion (Q.sliceCompletionMap wf) * ∏ j, Q.sliceBoundaryInCompletion j ^ bf j := by
      have e : (⟨fb, hfb⟩ : Q.sliceChart.R) = wf * ∏ j, Q.sliceChart.monomialParam j ^ bf j := by
        apply Subtype.ext
        show fb = ((wf * ∏ j, Q.sliceChart.monomialParam j ^ bf j : Q.sliceChart.R) : Q.sliceAmbient)
        rw [hfbeq, Subalgebra.coe_mul, SubmonoidClass.coe_finsetProd]
        simp [RationalChart.monomial]
      rw [e, map_mul, map_mul, map_prod, map_prod]
      simp only [map_pow]; rfl
    have hM : Q.completionInclusion (Q.sliceCompletionMap (sliceScaleMonomial Q.sliceChart Q.scaleExponent)) = ∏ j, Q.sliceBoundaryInCompletion j ^ Q.scaleExponent j := by
      unfold sliceScaleMonomial; rw [map_prod, map_prod]; simp only [map_pow]; rfl
    rw [hM] at hsm
    obtain ⟨s, hs, hs'⟩ := exists_unit_monomial_factor_of_small Q.sliceBoundaryInCompletion (Q.completionInclusion (Q.sliceCompletionMap wf)) ((hwf.map Q.sliceCompletionMap).map Q.completionInclusion) bf Q.scaleExponent hbe N hbf _ hsm
    refine ⟨s, hs, ?_⟩
    rw [hF, hs', ← hF]; ring
  intro fb gb hfb hgb hfbA hgbA hgb0 hgbU f g hfO hgO hjf hjg
  refine ⟨fun N => ?_, fun N hf hg => ?_, fun wg bg hwg hgbeq => ⟨fun N hg hbg => ?_, ?_⟩⟩
  · exact D.K.div_mem (mem_chartRing_inf_field_iff.mp (hphiO1 N f hfO)).2 (mem_chartRing_inf_field_iff.mp (hphiO1 N g hgO)).2
  · have h1 := hkey f hfO fb hfb hjf N hf
    have h2 := hkey g hgO gb hgb hjg N hg
    have := Ideal.sub_mem _ (Ideal.mul_mem_right (Q.completionInclusion (Q.sliceCompletionMap ⟨gb, hgb⟩)) _ h1)
      (Ideal.mul_mem_left _ (Q.completionInclusion (Q.sliceCompletionMap ⟨fb, hfb⟩)) h2)
    convert this using 1; ring
  · exact hfac g hgO gb hgb hjg wg bg hwg hgbeq N hg hbg
  · intro wf bf hwf hfbeq N hN
    have hfR : truncatedFlow P.normalizedDerivation P.sliceElement N f ∈ P.chart.R := (mem_chartRing_inf_field_iff.mp (hphiO1 N f hfO)).1
    have hgR : truncatedFlow P.normalizedDerivation P.sliceElement N g ∈ P.chart.R := (mem_chartRing_inf_field_iff.mp (hphiO1 N g hgO)).1
    obtain ⟨sf, hsf, hβf⟩ := hfac f hfO fb hfb hjf wf bf hwf hfbeq N hfR (fun j => (hN j).2)
    obtain ⟨sg, hsg, hβg⟩ := hfac g hgO gb hgb hjg wg bg hwg hgbeq N hgR (fun j => (hN j).1)
    set m0 := N + 1 - max (Finset.univ.sup bf) (Finset.univ.sup bg) with hm0
    have hsf' : Q.IsBoundarySmall m0 sf := Ideal.pow_le_pow_right (by omega) hsf
    have hsg' : Q.IsBoundarySmall m0 sg := Ideal.pow_le_pow_right (by omega) hsg
    have hm1 : 1 ≤ m0 := by
      have : max (Finset.univ.sup bf) (Finset.univ.sup bg) ≤ N :=
        max_le (Finset.sup_le fun j _ => (hN j).2) (Finset.sup_le fun j _ => (hN j).1)
      omega
    obtain ⟨u, hu⟩ := hunit1 m0 hm1 sg hsg'
    refine ⟨(sf - sg) * ↑u⁻¹, Ideal.mul_mem_right _ _ (Ideal.sub_mem _ hsf' hsg'), ?_⟩
    intro x ⟨a, b, hb0, hab, hx⟩

    have hG0 : Q.completionInclusion (Q.sliceCompletionMap ⟨gb, hgb⟩) ≠ 0 := by
      intro h0
      apply hgb0
      have : (⟨gb, hgb⟩ : Q.sliceChart.R) = 0 := hinj (by simpa using h0)
      exact congrArg Subtype.val this
    have hΦg0 : truncatedFlow P.normalizedDerivation P.sliceElement N g ≠ 0 := by
      intro h0
      have e : (⟨truncatedFlow P.normalizedDerivation P.sliceElement N g, hgR⟩ : P.chart.R) = 0 := Subtype.ext h0
      rw [e, map_zero, map_zero] at hβg
      rcases mul_eq_zero.mp hβg.symm with h | h
      · exact hG0 h
      · rw [← hu] at h; exact u.ne_zero h
    refine ⟨⟨_, hfR⟩, ⟨_, hgR⟩, hΦg0, rfl, ?_⟩

    have hB0 : algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.completionInclusion (Q.sliceCompletionMap b)) ≠ 0 := by
      intro h0
      rw [IsFractionRing.to_map_eq_zero_iff] at h0
      apply hb0
      have : b = 0 := hinj (by simpa using h0)
      rw [this]; rfl
    have hcross : (⟨fb, hfb⟩ : Q.sliceChart.R) * b = a * ⟨gb, hgb⟩ := by
      apply Subtype.ext
      rw [Subalgebra.coe_mul, Subalgebra.coe_mul]
      rw [div_eq_div_iff hgb0 hb0] at hab
      rw [hab]
    have hFG : algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.completionInclusion (Q.sliceCompletionMap ⟨fb, hfb⟩)) =
        x * algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.completionInclusion (Q.sliceCompletionMap ⟨gb, hgb⟩)) := by
      have h1 := congrArg (fun z => algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.completionInclusion (Q.sliceCompletionMap z))) hcross
      simp only [map_mul] at h1
      rw [hx] at h1
      apply mul_right_cancel₀ hB0
      rw [h1]; ring
    have hsu : (1 + sg) * (1 + (sf - sg) * ↑u⁻¹) = 1 + sf := by
      have : (1 + sg) * ↑u⁻¹ = 1 := by rw [← hu]; exact u.mul_inv
      linear_combination (sf - sg) * this
    rw [hβf, hβg]
    have h3 := congrArg (algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField) hsu
    simp only [map_mul] at h3 ⊢
    linear_combination (algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (1 + sf)) * hFG - x * algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.completionInclusion (Q.sliceCompletionMap ⟨gb, hgb⟩)) * h3

end Foliation.AllRanks.Local.Slicing
