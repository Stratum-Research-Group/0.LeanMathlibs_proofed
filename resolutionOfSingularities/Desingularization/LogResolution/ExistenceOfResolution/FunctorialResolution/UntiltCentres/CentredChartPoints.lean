import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterExistence.CenteredValuations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterExistence.ExistenceOfCenters
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterExistence.RealValuations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartPointLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.AffineValuationTest
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubeRelations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.AffineStructureMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.EtaleLifting
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.GlobalIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.RingNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.ValuationPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.ClosedCover
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.CentredChartPoints
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.exists_chart_point_centred_at {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (K : X.V.IdealSheafData) (W : Scheme.{u}) (ν : W ⟶ X.V) (hν : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup ν K)
    (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X.V p) (L : Fin s → Finset (Fin χ.n)) (γ : Fin χ.n → ℕ) (hχ : χ.IsStrictWithColours X L γ)
    (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp) (hF1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp)
    (w : W) (hw : w ∈ ((X.π.comap ν).support : Set W)) (hwχ : ν.base w ∈ Set.range χ.c.base) :
    ∃ j : χ.S →+* WittVector p O, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsCenterOfLift ν (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j) w := by
  have hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued Vp := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralOverIdealValuation.isNoetherianRing_intLocalization.{u} p
  have : LocallyOfFiniteType X.str := X.crs.2.1
  have : IsLocallyNoetherian X.V := LocallyOfFiniteType.isLocallyNoetherian X.str
  have hft : LocallyOfFiniteType (ν ≫ X.str) := by
    obtain ⟨B, b, ν', hb, hνb, hfin, -⟩ := hν
    have : LocallyOfFiniteType b := _root_.Desingularization.Blowup.locallyOfFiniteType_of_isBlowupAlongIdealSheaf hb
    have : LocallyOfFiniteType ν := by rw [← hνb]; infer_instance
    infer_instance
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (ν ≫ X.str)
  obtain ⟨_, ⟨UV, hUV, rfl⟩, hνUV, -⟩ :=
    X.V.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (ν.base w)) isOpen_univ
  obtain ⟨_, ⟨U', hU', rfl⟩, hwU', hU'le⟩ :=
    W.isBasis_affineOpens.exists_subset_of_mem_open (show w ∈ ((ν ⁻¹ᵁ UV : W.Opens) : Set W) from hνUV)
      (ν ⁻¹ᵁ UV).isOpen
  have hle : U' ≤ ν ⁻¹ᵁ UV := fun x hx => hU'le hx
  have hUVm : UV ∈ X.V.affineOpens := hUV
  replace hUV : IsAffineOpen UV := hUV
  replace hU' : IsAffineOpen U' := hU'
  let φU : Γ(X.V, UV) →+* Γ(W, U') := (ν.appLE UV U' hle).hom
  obtain ⟨wR, hwR1, hwRb, hwRp⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterExistence.exists_real_valuation_at X K ν hν U' w hwU'
  have hwRP : ∀ a, wR a < 1 ↔ a ∈ (hU'.primeIdealOf ⟨w, hwU'⟩).asIdeal := fun a =>
    (hwRb a).trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterExistence.mem_primeIdealOf_iff hU' ⟨w, hwU'⟩ a).symm
  have hνwZ : ν.base w ∈ (X.π.support : Set X.V) := by
    rw [Scheme.IdealSheafData.support_comap] at hw; exact hw
  have hπP : ∀ a ∈ X.π.ideal ⟨UV, hUVm⟩, wR (φU a) < 1 := by
    intro a ha
    have hz := (Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨UV, hUVm⟩) hνUV).1 hνwZ
    have h1 : a ∈ (hUV.primeIdealOf ⟨ν.base w, hνUV⟩).asIdeal :=
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterExistence.mem_primeIdealOf_iff hUV _ a).2 ((Scheme.mem_zeroLocus_iff _ _ _).1 hz a ha)
    rw [← IsAffineOpen.comap_primeIdealOf_appLE UV hUV U' hU' hle hwU'] at h1
    exact (hwRP _).2 h1
  have hpπ : ((p : ℕ) : Γ(X.V, UV)) ∈ X.π.ideal ⟨UV, hUVm⟩ := X.crs.2.2.2.2.2.1 ⟨UV, hUVm⟩
  have hwp : wR ((p : ℕ) : Γ(W, U')) < 1 := by
    have := hπP _ hpπ; rwa [map_natCast] at this
  obtain ⟨ξ, hξ, ηR, hηR⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.exists_untilt_point_of_valuation O Vp hAC hF1 Γ(W, U') (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.structureMapOnAffine (ν ≫ X.str) ⟨U', hU'⟩)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.structureMapOnAffine_finiteType _ _ hft) wR hwR1 hwp
  let m : PrimeSpectrum (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ) := ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.normLtOneIdeal Vp ξ hC hξ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.normLtOneIdeal_isPrime Vp ξ hC hξ⟩
  have hm : PrimeSpectrum.comap ηR m = hU'.primeIdealOf ⟨w, hwU'⟩ := by
    ext a
    show ηR a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.normLtOneIdeal Vp ξ hC hξ ↔ _
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.mem_normLtOneIdeal_iff, hηR, hwRP]
  let ψW : Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ)) ⟶ W := Spec.map (CommRingCat.ofHom ηR) ≫ hU'.fromSpec
  have hψWm : ψW.base m = w := by
    show hU'.fromSpec.base ((Spec.map (CommRingCat.ofHom ηR)).base m) = w
    have e : (Spec.map (CommRingCat.ofHom ηR)).base m = PrimeSpectrum.comap ηR m := rfl
    rw [e, hm]
    exact hU'.fromSpec_primeIdealOf _
  let ηU : Γ(X.V, UV) →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ := ηR.comp φU
  have hηU : ∀ a, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ (ηU a) = wR (φU a) := fun a => hηR _
  have hψ : ψW ≫ ν = Spec.map (CommRingCat.ofHom ηU) ≫ hUV.fromSpec := by
    show Spec.map (CommRingCat.ofHom ηR) ≫ hU'.fromSpec ≫ ν = _
    rw [← IsAffineOpen.SpecMap_appLE_fromSpec ν hUV hU' hle, ← Category.assoc, ← Spec.map_comp]
    rfl
  have hψm : (Spec.map (CommRingCat.ofHom ηU) ≫ hUV.fromSpec).base m ∈ Set.range χ.c.base := by
    rw [← hψ]
    show ν.base (ψW.base m) ∈ _
    rw [hψWm]; exact hwχ
  obtain ⟨η, hη⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.etale_maps_lift_untilt_points O Vp hAC hF1 ξ hξ X.V _ χ.c χ.et _ m (fun x => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.mem_normLtOneIdeal_iff Vp ξ hC hξ x) hψm
  set g : χ.S ⧸ Ideal.span {χ.C.equation p} := Ideal.Quotient.mk _ (∏ i, χ.C.coord i ^ χ.C.α i) with hg
  obtain ⟨Iπ, hIπs, hIπ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.exists_globalIdealOfSpec_comap_eq ⟨UV, hUVm⟩ χ.c η ηU hη X.π
  have hIπg : Iπ = Ideal.span {g} := by
    apply SetLike.coe_injective; rw [← hIπs]; exact hχ.2.2.2.2.1
  rw [hIπg, Ideal.map_span, Set.image_singleton] at hIπ
  have hlt : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ (η g) < 1 := by
    have hmem : η g ∈ Ideal.span {η g} := Ideal.subset_span rfl
    rw [hIπ] at hmem
    have hle' : (X.π.ideal ⟨UV, hUVm⟩).map ηU ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.normLtOneIdeal Vp ξ hC hξ := by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      show _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ (ηU a) < 1
      rw [hηU]; exact hπP a ha
    exact hle' hmem
  have hpos : 0 < _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ (η g) := by
    have hmem : ηU ((p : ℕ) : Γ(X.V, UV)) ∈ Ideal.span {η g} := by
      rw [hIπ]; exact Ideal.mem_map_of_mem _ hpπ
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 hmem
    have h' : wR ((p : ℕ) : Γ(W, U')) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ (η g) := by
      have e1 : wR ((p : ℕ) : Γ(W, U')) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ (ηU ((p : ℕ) : Γ(X.V, UV))) := by
        rw [hηU, map_natCast φU]
      rw [e1, ← hr, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.untiltRingNorm_mul Vp ξ hC hξ]
      exact mul_le_of_le_one_left (by positivity) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointsOnCharts.untiltRingNorm_le_one Vp ξ hC hξ r)
    exact lt_of_lt_of_le (pos_iff_ne_zero.2 hwRp) h'
  obtain ⟨j, hj, hjξ, hjη⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.exists_chart_point_lift p X.V χ O Vp hAC hF1 ξ hξ η
    ⟨Function.surjInv Ideal.Quotient.mk_surjective (η g), Function.surjInv_eq _ _, hpos, hlt⟩
  refine ⟨j, hj, ?_⟩
  let e : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ ≃+* (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)}) := Ideal.quotEquivOfEq hjξ.symm
  refine ⟨Spec.map (CommRingCat.ofHom e.toRingHom) ≫ ψW, ?_, fun x hx => ?_⟩
  · rw [Category.assoc, hψ, ← hη, ← Category.assoc, ← Spec.map_comp]
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint
    congr 2
    apply CommRingCat.hom_ext
    apply Ideal.Quotient.ringHom_ext
    ext s0
    simp [e, ← hjη, Ideal.quotEquivOfEq_mk, Ideal.quotientMap_mk]
  · have hxm : x.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal x).1 hx
    let y : PrimeSpectrum (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ) := PrimeSpectrum.comap e.toRingHom x
    have hy : y.asIdeal.IsMaximal := Ideal.comap_isMaximal_of_surjective _ e.surjective
    have hy' : y = m := PrimeSpectrum.ext
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterExistence.closed_point_eq_maximal_ideal Vp ξ hC hξ y ((PrimeSpectrum.isClosed_singleton_iff_isMaximal y).2 hy))
    have e2 : (Spec.map (CommRingCat.ofHom e.toRingHom)).base x = y := rfl
    show ψW.base ((Spec.map (CommRingCat.ofHom e.toRingHom)).base x) = w
    rw [e2, hy', hψWm]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltCentres.CentredChartPoints
