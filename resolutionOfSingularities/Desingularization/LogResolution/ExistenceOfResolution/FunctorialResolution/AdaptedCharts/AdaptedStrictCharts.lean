import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.SpanSingletonComaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.SquareOfMaximalIdeal
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.UntiltPointsOnOtherCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleExtensionCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleExtensionLogLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GermShrinkingExistence
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedCharts.ValuationRingCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetExponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.Assembly
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.ChartsFromGermShrinking
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.StrictChartsFromLocalData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.RootedIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.AdaptedStrictCharts
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.exists_strict_chart (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.StrictEtaleLogChartsExist.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictCharts.strict_charts_of_chart_cores p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.strict_charts_of_parts p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.local_chart_of_valuation_ring p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.germ_shrink p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.germ_charts_exist p))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.isColoredSncScheme {p : ℕ} [Fact p.Prime] (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsColoredSncScheme p E.s E.boundaryIdeal E.colorDivisor := by
  have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.isColoredSncScheme_rootedIdeal E
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.support_rootedIdeal_eq] at h
  exact h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.boundary_eq_pow_mul_unit {p : ℕ} [Fact p.Prime] (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) : E.boundaryFunction = E.T' ^ E.r0 * E.w := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.exists_strict_chart_through_zero_of_boundary {p : ℕ} [Fact p.Prime] (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (z : E.EE) (hz : z ∈ E.EE.zeroLocus (U := ⊤) {E.T'}) :
    ∃ χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart E.EE p, IsOpenImmersion χ.c ∧ z ∈ Set.range χ.c.base ∧ χ.IsStrictForRootedSetup E ∧
      Ideal.span {Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i)} =
        Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).hom (χ.c.appTop E.boundaryFunction)} ∧
      ∃ Tl : χ.S, χ.IsLiftOfSection E.boundaryFunction Tl ∧ ∃ k ∈ χ.C.xs, ∃ (r : ℕ) (v : χ.S), IsUnit v ∧ Tl = χ.C.coord k ^ r * v := by
  have hzS : z ∈ (E.boundaryIdeal.support : Set E.EE) := by
    rw [show E.boundaryIdeal = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.rootedIdeal E from rfl, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.support_rootedIdeal_eq]
    exact hz
  obtain ⟨χ₀, L, hoi, ⟨w, hw⟩, -, -, hdom, -, hπ, hcol, hTm⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.exists_strict_chart p E.EE E.s E.boundaryIdeal E.colorDivisor (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.isColoredSncScheme E) ⊤ z trivial hzS
  obtain ⟨γ, hαγ, hγ⟩ := hTm (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.rootIdeal E) E.r0 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.rootIdeal_isLocallyPrincipalNonZeroDivisor E) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.rootIdeal_pow_eq_rootedIdeal E)
  set R := χ₀.S ⧸ Ideal.span {χ₀.C.equation p} with hR
  set a : R := (Scheme.ΓSpecIso (CommRingCat.of R)).hom (χ₀.c.appTop E.T') with ha
  set wv : R := (Scheme.ΓSpecIso (CommRingCat.of R)).hom (χ₀.c.appTop E.w) with hwv
  have hspanγ : Ideal.span {Ideal.Quotient.mk (Ideal.span {χ₀.C.equation p}) (∏ i, χ₀.C.coord i ^ γ i)} = Ideal.span {a} := by
    have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.globalIdealOfSpec_comap_span_singleton χ₀.c E.T'
    rw [show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.rootIdeal E = Scheme.IdealSheafData.ofIdealTop (Ideal.span {E.T'}) from rfl] at hγ
    exact SetLike.coe_injective (hγ.symm.trans h1)
  subst hw
  have := hoi
  have := hdom
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.1 hspanγ
  have hPp : (show PrimeSpectrum R from w).asIdeal.IsPrime := (show PrimeSpectrum R from w).isPrime
  have haP : a ∈ (show PrimeSpectrum R from w).asIdeal := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.mem_zeroLocus_comp χ₀.c w E.T').1 hz
  have ha2 : a ∉ (show PrimeSpectrum R from w).asIdeal ^ 2 := fun h2 => E.T'_param _ hz (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.germ_mem_maximalIdeal_sq_of_mem_sq χ₀.c w E.T' h2)
  have hX : ∏ i, (Ideal.Quotient.mk (Ideal.span {χ₀.C.equation p}) (χ₀.C.coord i)) ^ γ i = a * ↑u⁻¹ := by
    rw [← hu, mul_assoc, Units.mul_inv, mul_one, map_prod]
    simp only [map_pow]
  obtain ⟨k, hγk, hoth⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.exists_single_coordinate_of_not_mem_sq _ γ a u⁻¹ hX _ haP ha2
  have hwu : IsUnit wv := (E.w_unit.map _).map _
  obtain ⟨et, het⟩ := Ideal.Quotient.mk_surjective ((↑(u ^ E.r0) : R) * wv)
  have heu : IsUnit ((↑(u ^ E.r0) : R) * wv) := (u ^ E.r0).isUnit.mul hwu
  set Q : χ₀.S := ∏ i ∈ Finset.univ.erase k, χ₀.C.coord i ^ γ i with hQ
  set h : χ₀.S := et * Q with hh
  have hhP : Ideal.Quotient.mk (Ideal.span {χ₀.C.equation p}) h ∉ (show PrimeSpectrum R from w).asIdeal := by
    rw [hh, map_mul, het, hQ, map_prod]
    intro hm
    rcases Ideal.IsPrime.mem_or_mem hPp hm with h1 | h1
    · exact Ideal.IsPrime.ne_top hPp (Ideal.eq_top_of_isUnit_mem _ h1 heu)
    · obtain ⟨i, hi, hiP⟩ := Ideal.IsPrime.prod_mem_iff.1 h1
      exact hoth i (Finset.ne_of_mem_erase hi) (by rwa [map_pow] at hiP)
  have hTbar : (Scheme.ΓSpecIso (CommRingCat.of R)).hom (χ₀.c.appTop E.boundaryFunction) =
      Ideal.Quotient.mk (Ideal.span {χ₀.C.equation p}) ((χ₀.C.coord k ^ γ k * Q) ^ E.r0 * et) := by
    have hXk : Ideal.Quotient.mk (Ideal.span {χ₀.C.equation p}) (∏ i, χ₀.C.coord i ^ γ i) =
        Ideal.Quotient.mk (Ideal.span {χ₀.C.equation p}) (χ₀.C.coord k ^ γ k * Q) := by
      rw [hQ, Finset.mul_prod_erase Finset.univ (fun i => χ₀.C.coord i ^ γ i) (Finset.mem_univ k)]
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.boundary_eq_pow_mul_unit, map_mul, map_mul, map_pow, map_pow, map_mul, map_pow, het, ← hXk]
    change (a ^ E.r0 * wv) = _
    rw [← hu, Units.val_pow_eq_pow_val]
    ring
  have hgen0 : Ideal.span {Ideal.Quotient.mk (Ideal.span {χ₀.C.equation p}) (∏ i, χ₀.C.coord i ^ χ₀.C.α i)} =
      Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of R)).hom (χ₀.c.appTop E.boundaryFunction)} :=
    SetLike.coe_injective (hπ.symm.trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.globalIdealOfSpec_comap_span_singleton χ₀.c E.boundaryFunction))
  set χ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedCharts.localizedChart χ₀ h with hχ
  have hc : χ.c = Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ₀ (Localization.Away h) (p := p))) ≫ χ₀.c := rfl
  have hoiχ : IsOpenImmersion χ.c := by
    have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedCharts.isOpenImmersion_localizationMap χ₀ h
    rw [hc]
    exact @IsOpenImmersion.comp _ _ _ _ _ h1 hoi
  have hΓ : (Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).hom (χ.c.appTop E.boundaryFunction) =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ₀ (Localization.Away h) (p := p) ((Scheme.ΓSpecIso (CommRingCat.of R)).hom (χ₀.c.appTop E.boundaryFunction)) := by
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.gammaSpecIso_specMap_global_section (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ₀ (Localization.Away h) (p := p)) (χ₀.c.appTop E.boundaryFunction)
  have hgen : Ideal.span {Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i)} =
      Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).hom (χ.c.appTop E.boundaryFunction)} := by
    have := congrArg (Ideal.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ₀ (Localization.Away h) (p := p))) hgen0
    rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap_mk] at this
    rw [hΓ]
    refine Eq.trans ?_ this
    congr 2
    simp only [map_prod, map_pow]
    rfl
  obtain ⟨w₁, hw₁⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedCharts.mem_range_localizationMap_iff χ₀ h w).1 hhP
  refine ⟨χ, hoiχ, ⟨w₁, congrArg (fun y => χ₀.c.base y) hw₁⟩, ⟨?_, fun n => ⟨L n, (hcol n).1, ?_⟩⟩, hgen, ?_⟩
  · rw [show E.boundaryIdeal = Scheme.IdealSheafData.ofIdealTop (Ideal.span {E.boundaryFunction}) from rfl, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.globalIdealOfSpec_comap_span_singleton χ.c E.boundaryFunction,
      ← hgen]
  · have e1 : χ.c.base ⁻¹' E.colorDivisor n =
        (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ₀ (Localization.Away h) (p := p)))).base ⁻¹' (χ₀.c.base ⁻¹' E.colorDivisor n) := rfl
    rw [e1, (hcol n).2, Set.preimage_iUnion₂]
    exact Set.iUnion₂_congr fun l _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedCharts.preimage_coordinateZeroLocus χ₀ h l
  · refine ⟨algebraMap χ₀.S (Localization.Away h) ((χ₀.C.coord k ^ γ k * Q) ^ E.r0 * et), ?_, k, ?_, γ k * E.r0,
      algebraMap χ₀.S (Localization.Away h) (Q ^ E.r0 * et), ?_, ?_⟩
    · show (Scheme.ΓSpecIso _).hom (χ.c.appTop E.boundaryFunction) = Ideal.Quotient.mk _ _
      rw [hΓ, hTbar, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap_mk]
      rfl
    · by_contra hk
      have h0 := χ₀.C.α_zero k hk
      rw [hαγ k] at h0
      have hr := E.r0_pos
      have := Nat.mul_pos (show 0 < E.r0 by omega) hγk
      omega
    · have hu_h : IsUnit (algebraMap χ₀.S (Localization.Away h) h) := IsLocalization.Away.algebraMap_isUnit h
      rw [hh, map_mul] at hu_h
      rw [map_mul, map_pow]
      exact ((isUnit_of_mul_isUnit_right hu_h).pow _).mul (isUnit_of_mul_isUnit_left hu_h)
    · show _ = (algebraMap χ₀.S (Localization.Away h) (χ₀.C.coord k)) ^ (γ k * E.r0) * _
      rw [← map_pow, ← map_mul]
      congr 1
      ring

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.exists_adapted_strict_chart (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExistsAdaptedStrictChart.{u} p := by
  intro E O _ _ _ Vp hAC hSF χ' j' hj' h0 h1
  obtain ⟨x, hsp, hxZ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.exists_closed_point_in_zeroLocus_of_functionNorm_lt_one Vp χ' j' hj' E.boundaryFunction h1
  have hz : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ' j').base x ∈ E.EE.zeroLocus (U := ⊤) {E.T'} := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.boundary_eq_pow_mul_unit, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.zeroLocus_rootedElement_eq E] at hxZ
    exact hxZ
  obtain ⟨χ, hoi, ⟨w₁, hw₁⟩, hst, hgen, hTA⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.exists_strict_chart_through_zero_of_boundary E _ hz
  have := hoi
  obtain ⟨j, hCh, hSame⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.exists_untilt_point_on_other_chart Vp hAC hSF E.boundaryFunction χ' j' hj' h0 h1 x hsp χ ⟨w₁, hw₁⟩ hgen
  exact ⟨χ, j, hst, hCh, hTA, hSame⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.AdaptedStrictCharts
