import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.LocalizedPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.AdaptedStrictCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.SpanSingletonComaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.SquareOfMaximalIdeal
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.UntiltPointsOnOtherCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleExtensionCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.EtaleExtensionLogLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedCharts.ValuationRingCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetExponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartResidueMap
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartResidueMapSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.AdaptedLocalization
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.rho_monomial_eq_zero (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.residueMap Vp (j (∏ i, χ.C.coord i ^ χ.C.α i)) = 0 := by
  obtain ⟨⟨τ, hL⟩, -⟩ := hj
  have hfac : ∀ i, ∃ u : (WittVector p O)ˣ,
      j (χ.C.coord i ^ χ.C.α i) = WittVector.teichmuller p (τ i ^ χ.C.α i) * u := by
    intro i
    by_cases hi : i ∈ χ.C.xs
    · obtain ⟨w, hw, hwe⟩ := hL.1 i hi
      exact ⟨hw.unit ^ χ.C.α i, by rw [map_pow, hwe, mul_pow, map_pow, Units.val_pow_eq_pow_val, IsUnit.unit_spec]⟩
    · exact ⟨1, by rw [χ.C.α_zero i hi]; simp⟩
  choose u hu using hfac
  have hprod : j (∏ i, χ.C.coord i ^ χ.C.α i) =
      WittVector.teichmuller p (∏ i, τ i ^ χ.C.α i) * ((∏ i, u i : (WittVector p O)ˣ) : WittVector p O) := by
    rw [map_prod, Finset.prod_congr rfl (fun i _ => hu i), Finset.prod_mul_distrib, map_prod, Units.coe_prod]
  rw [hprod, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.residueMap_eq_zero_iff, map_mul]
  simp only [WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (Vp.le_one _)) hL.2.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.exists_adapted_localization (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (χ₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Er.EE p) [IsOpenImmersion χ₀.c]
    (hdom : IsDomain (χ₀.S ⧸ Ideal.span {χ₀.C.equation p})) {γ : Fin χ₀.n → ℕ} {r : ℕ} (hr : 1 ≤ r)
    (hαγ : ∀ i, χ₀.C.α i = r * γ i)
    (hπ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (Er.boundaryIdeal.comap χ₀.c) =
      (Ideal.span {Ideal.Quotient.mk (Ideal.span {χ₀.C.equation p}) (∏ i, χ₀.C.coord i ^ χ₀.C.α i)} : Set _))
    (hTm : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec ((Scheme.IdealSheafData.ofIdealTop (Ideal.span {Er.T'})).comap χ₀.c) =
      (Ideal.span {Ideal.Quotient.mk (Ideal.span {χ₀.C.equation p}) (∏ i, χ₀.C.coord i ^ γ i)} : Set _))
    (L : Fin 1 → Finset (Fin χ₀.n))
    (hcol : ∀ n, L n ⊆ χ₀.C.xs ∧
      χ₀.c ⁻¹' Er.colorDivisor n = ⋃ l ∈ L n, (Spec (CommRingCat.of (χ₀.S ⧸ Ideal.span {χ₀.C.equation p}))).zeroLocus (U := ⊤)
        {(Scheme.ΓSpecIso (CommRingCat.of (χ₀.S ⧸ Ideal.span {χ₀.C.equation p}))).inv (Ideal.Quotient.mk _ (χ₀.C.coord l))})
    (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (jB : χ₀.S →+* WittVector p O) (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ₀ jB) :
    ∃ h : χ₀.S, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.residueMap Vp (jB h) ≠ 0 ∧ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedCharts.localizedChart χ₀ h).IsStrictForRootedSetup Er ∧
      ∃ Tl0 : χ₀.S, χ₀.IsLiftOfSection Er.boundaryFunction Tl0 ∧
        Ideal.span {Ideal.Quotient.mk (Ideal.span {χ₀.C.equation p}) (∏ i, χ₀.C.coord i ^ χ₀.C.α i)} =
          Ideal.span {Ideal.Quotient.mk (Ideal.span {χ₀.C.equation p}) Tl0} ∧
        ∃ k ∈ χ₀.C.xs, ∃ (e : ℕ) (v : χ₀.S), IsUnit (algebraMap χ₀.S (Localization.Away h) v) ∧
          Tl0 = χ₀.C.coord k ^ e * v := by
  classical
  set R := χ₀.S ⧸ Ideal.span {χ₀.C.equation p} with hR
  set a : R := (Scheme.ΓSpecIso (CommRingCat.of R)).hom (χ₀.c.appTop Er.T') with ha
  set wv : R := (Scheme.ΓSpecIso (CommRingCat.of R)).hom (χ₀.c.appTop Er.w) with hwv
  have hspanγ : Ideal.span {Ideal.Quotient.mk (Ideal.span {χ₀.C.equation p}) (∏ i, χ₀.C.coord i ^ γ i)} = Ideal.span {a} :=
    SetLike.coe_injective (hTm.symm.trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.globalIdealOfSpec_comap_span_singleton χ₀.c Er.T'))
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.1 hspanγ
  have hFFker : ∀ s ∈ Ideal.span {χ₀.C.equation p}, ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.residueMap Vp).comp jB) s = 0 := by
    intro s hs
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hs
    rw [RingHom.comp_apply, map_mul, map_mul,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.residueMap_eq_zero_of_mem_span Vp hj.2 (Ideal.mem_span_singleton_self _), mul_zero]
  set ρR : R →+* O ⧸ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.valLtOneIdeal Vp := Ideal.Quotient.lift _ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.residueMap Vp).comp jB) hFFker with hρRd
  have hρR : ∀ s, ρR (Ideal.Quotient.mk _ s) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.residueMap Vp (jB s) := fun s => Ideal.Quotient.lift_mk _ _ _
  have hPR : (RingHom.ker ρR).IsPrime := RingHom.ker_isPrime ρR
  set w : Spec (CommRingCat.of R) := (⟨RingHom.ker ρR, hPR⟩ : PrimeSpectrum R) with hw
  have hmemP : ∀ s, Ideal.Quotient.mk _ s ∈ (show PrimeSpectrum R from w).asIdeal ↔
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ResidueMap.residueMap Vp (jB s) = 0 := fun s => by
    show ρR _ = 0 ↔ _
    rw [hρR]
  have hPp : (show PrimeSpectrum R from w).asIdeal.IsPrime := hPR
  have haP : a ∈ (show PrimeSpectrum R from w).asIdeal := by
    have h1 := (hmemP _).2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.rho_monomial_eq_zero Vp χ₀ jB hj)
    have h2 : (∏ i, χ₀.C.coord i ^ χ₀.C.α i) = (∏ i, χ₀.C.coord i ^ γ i) ^ r := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hαγ, ← pow_mul, mul_comm]
    rw [h2, map_pow] at h1
    have h3 := hPp.mem_of_pow_mem _ h1
    rw [← hu]
    exact Ideal.mul_mem_right _ _ h3
  have hz : χ₀.c.base w ∈ Er.EE.zeroLocus (U := ⊤) {Er.T'} := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.mem_zeroLocus_comp χ₀.c w Er.T').2 haP
  have ha2 : a ∉ (show PrimeSpectrum R from w).asIdeal ^ 2 := fun h2 => Er.T'_param _ hz (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.germ_mem_maximalIdeal_sq_of_mem_sq χ₀.c w Er.T' h2)
  have hX : ∏ i, (Ideal.Quotient.mk (Ideal.span {χ₀.C.equation p}) (χ₀.C.coord i)) ^ γ i = a * ↑u⁻¹ := by
    rw [← hu, mul_assoc, Units.mul_inv, mul_one, map_prod]
    simp only [map_pow]
  obtain ⟨k, hγk, hoth⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.exists_single_coordinate_of_not_mem_sq _ γ a u⁻¹ hX _ haP ha2
  have hwu : IsUnit wv := (Er.w_unit.map _).map _
  obtain ⟨et, het⟩ := Ideal.Quotient.mk_surjective ((↑(u ^ Er.r0) : R) * wv)
  have heu : IsUnit ((↑(u ^ Er.r0) : R) * wv) := (u ^ Er.r0).isUnit.mul hwu
  set Q : χ₀.S := ∏ i ∈ Finset.univ.erase k, χ₀.C.coord i ^ γ i with hQ
  set h : χ₀.S := et * Q with hh
  have hhP : Ideal.Quotient.mk (Ideal.span {χ₀.C.equation p}) h ∉ (show PrimeSpectrum R from w).asIdeal := by
    rw [hh, map_mul, het, hQ, map_prod]
    intro hm
    rcases Ideal.IsPrime.mem_or_mem hPp hm with h1 | h1
    · exact Ideal.IsPrime.ne_top hPp (Ideal.eq_top_of_isUnit_mem _ h1 heu)
    · obtain ⟨i, hi, hiP⟩ := Ideal.IsPrime.prod_mem_iff.1 h1
      exact hoth i (Finset.ne_of_mem_erase hi) (by rwa [map_pow] at hiP)
  have hTbar : (Scheme.ΓSpecIso (CommRingCat.of R)).hom (χ₀.c.appTop Er.boundaryFunction) =
      Ideal.Quotient.mk (Ideal.span {χ₀.C.equation p}) ((χ₀.C.coord k ^ γ k * Q) ^ Er.r0 * et) := by
    have hXk : Ideal.Quotient.mk (Ideal.span {χ₀.C.equation p}) (∏ i, χ₀.C.coord i ^ γ i) =
        Ideal.Quotient.mk (Ideal.span {χ₀.C.equation p}) (χ₀.C.coord k ^ γ k * Q) := by
      rw [hQ, Finset.mul_prod_erase Finset.univ (fun i => χ₀.C.coord i ^ γ i) (Finset.mem_univ k)]
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.boundary_eq_pow_mul_unit, map_mul, map_mul, map_pow, map_pow, map_mul, map_pow, het, ← hXk]
    change (a ^ Er.r0 * wv) = _
    rw [← hu, Units.val_pow_eq_pow_val]
    ring
  have hgen0 : Ideal.span {Ideal.Quotient.mk (Ideal.span {χ₀.C.equation p}) (∏ i, χ₀.C.coord i ^ χ₀.C.α i)} =
      Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of R)).hom (χ₀.c.appTop Er.boundaryFunction)} :=
    SetLike.coe_injective (hπ.symm.trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.globalIdealOfSpec_comap_span_singleton χ₀.c Er.boundaryFunction))
  set χ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedCharts.localizedChart χ₀ h with hχ
  have hc : χ.c = Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ₀ (Localization.Away h) (p := p))) ≫ χ₀.c := rfl
  have hoiχ : IsOpenImmersion χ.c := by
    have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedCharts.isOpenImmersion_localizationMap χ₀ h
    rw [hc]
    exact @IsOpenImmersion.comp _ _ _ _ _ h1 inferInstance
  have hΓ : (Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).hom (χ.c.appTop Er.boundaryFunction) =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ₀ (Localization.Away h) (p := p) ((Scheme.ΓSpecIso (CommRingCat.of R)).hom (χ₀.c.appTop Er.boundaryFunction)) := by
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.gammaSpecIso_specMap_global_section (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ₀ (Localization.Away h) (p := p)) (χ₀.c.appTop Er.boundaryFunction)
  have hgen : Ideal.span {Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i)} =
      Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).hom (χ.c.appTop Er.boundaryFunction)} := by
    have := congrArg (Ideal.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ₀ (Localization.Away h) (p := p))) hgen0
    rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap_mk] at this
    rw [hΓ]
    refine Eq.trans ?_ this
    congr 2
    simp only [map_prod, map_pow]
    rfl
  refine ⟨h, fun h0 => hhP ((hmemP h).2 h0), ⟨?_, fun n => ⟨L n, (hcol n).1, ?_⟩⟩,
    (χ₀.C.coord k ^ γ k * Q) ^ Er.r0 * et, hTbar, by rw [hgen0, hTbar], k, ?_, γ k * Er.r0, Q ^ Er.r0 * et, ?_, ?_⟩
  · rw [show Er.boundaryIdeal = Scheme.IdealSheafData.ofIdealTop (Ideal.span {Er.boundaryFunction}) from rfl, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.globalIdealOfSpec_comap_span_singleton χ.c Er.boundaryFunction,
      ← hgen]
  · have e1 : χ.c.base ⁻¹' Er.colorDivisor n =
        (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartsOverMorphisms.etaleQuotientMap χ₀ (Localization.Away h) (p := p)))).base ⁻¹' (χ₀.c.base ⁻¹' Er.colorDivisor n) := rfl
    rw [e1, (hcol n).2, Set.preimage_iUnion₂]
    exact Set.iUnion₂_congr fun l _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalizedCharts.preimage_coordinateZeroLocus χ₀ h l
  · by_contra hk
    have h0 := χ₀.C.α_zero k hk
    rw [hαγ k] at h0
    have hr0 : 0 < r := hr
    have := Nat.mul_pos hr0 hγk
    omega
  · have hu_h : IsUnit (algebraMap χ₀.S (Localization.Away h) h) := IsLocalization.Away.algebraMap_isUnit h
    rw [hh, map_mul] at hu_h
    rw [map_mul, map_pow]
    exact ((isUnit_of_mul_isUnit_right hu_h).pow _).mul (isUnit_of_mul_isUnit_left hu_h)
  · ring

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedBaseChange.AdaptedLocalization
