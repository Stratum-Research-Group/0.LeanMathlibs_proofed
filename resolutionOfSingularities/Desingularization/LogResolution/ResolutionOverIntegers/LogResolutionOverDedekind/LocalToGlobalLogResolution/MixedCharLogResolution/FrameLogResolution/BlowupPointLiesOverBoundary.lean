import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ResidueKernelComap
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.CompositeValuationSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.CompositeSubalgebraNonUnits
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

universe u

noncomputable section

set_option synthInstance.maxHeartbeats 400000

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.UnitMultipleCoordinates

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.DisjointedDivisors

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem le_of_isLocalizationOf_of_dominates {B RY RB V : Subalgebra k K} (hY : IsLocalizationOf B RY) (hB : B ≤ RB) (hd : Dominates V RB)
    (hYV : RY ≤ V) : RY ≤ RB := by
  intro x hx
  obtain ⟨a, ha, b, hb, hu, rfl⟩ := hY.2 x hx
  have hbRB : IsUnitIn RB b := by
    by_contra hn
    exact (hd.2 ⟨hB hb, hn⟩).2 ⟨hYV hu.1, hu.2.1, hYV hu.2.2⟩
  rw [div_eq_mul_inv]
  exact mul_mem (hB ha) hbRB.2.2

variable {KH : Type u} [Field KH] [Algebra k KH]

theorem isUnitIn_residueMap_of_isUnitIn_compositeSubalgebra {O : Subalgebra k K} {ρ : O →ₐ[k] KH} {V : Subalgebra k KH} {x : O}
    (h : IsUnitIn (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.CompositeSubalgebraImage.compositeSubalgebra O ρ V) (x : K)) : IsUnitIn V (ρ x) := by
  obtain ⟨x', hx'V, hx'⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.CompositeSubalgebraImage.mem_compositeSubalgebra O ρ).1 h.1
  obtain ⟨y, hyV, hy⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.CompositeSubalgebraImage.mem_compositeSubalgebra O ρ).1 h.2.2
  have hxx : x' = x := Subtype.ext hx'
  subst hxx
  have hxy : x' * y = 1 := Subtype.ext (by
    change (x' : K) * (y : K) = 1
    rw [hy, mul_inv_cancel₀ h.2.1])
  have hρ : ρ x' * ρ y = 1 := by rw [← map_mul, hxy, map_one]
  exact ⟨hx'V, left_ne_zero_of_mul_eq_one hρ, by rw [← eq_inv_of_mul_eq_one_right hρ]; exact hyV⟩

end

variable {p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}} [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]

theorem coherentIdeal_subset_of_le {W : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hW : IsNormalVariety W) {J : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hJ : IsCoherentIdeal W J)
    {R R' : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} (hR : R ∈ W) (hR' : R' ∈ W) (hle : R ≤ R') : J R ⊆ J R' := by
  obtain ⟨B, hB, hRB, hBW⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.varietyProperties p).pt hW hR
  have hR'B : R' ∈ spec B := (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.varietyProperties p).chart_mem hW hBW hR' ((Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.le_of_mem_spec hRB).trans hle)
  obtain ⟨S, -, -, -, hS⟩ := hJ B hB hBW
  intro x hx
  rw [hS R hRB] at hx
  rw [hS R' hR'B]
  exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.mem_span_of_le hle hx

set_option maxHeartbeats 1000000 in
theorem blowupPointLiesOverBoundary (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] : BlowupPointLiesOverBoundary.{u} p := by
  intro K _ _ _ h _ j0 MM JJ hy c hc e P _ hu hπP Q _ hQc T hT φ hφ hφρ
  obtain ⟨hπ, hπP⟩ := hπP
  have hπO : c.π₀ ∈ h.O := hc.leO hc.πA
  have hWv : IsNormalVariety h.Wa := ((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.modelProperties p).var h.model).1
  have hIdl : IsCoherentIdeal h.Wa (pullback h.F.X h.F.π) := ((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.modelProperties p).var h.model).2.2.2.1.1
  have hTloc : IsLocalSubalgebra T := by
    obtain ⟨R, -, j, -, -, A, -, hTA, -⟩ := hT
    exact ((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.specAxioms p).spec_iff.1 hTA).1
  have hAT : ∀ a ∈ c.A, ∀ ha : a ∈ h.O, h.ρ ⟨a, ha⟩ ∈ T := fun a haA ha => by
    rw [← hφρ ⟨a, c.chartRing_le_fractionChart haA⟩ ha]; exact (φ _).2
  have hnu : ¬ IsUnitIn T (h.ρ ⟨c.π₀, hπO⟩) := by
    intro hU
    have hq : quotientStalkImage _ Q (⟨c.π₀, c.chartRing_le_fractionChart hc.πA⟩ : c.fractionChart) ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime Q) := by
      unfold quotientStalkImage
      rw [IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime Q) Q]
      have hm : (⟨c.π₀, c.chartRing_le_fractionChart hc.πA⟩ : c.fractionChart) ∈ Q.comap (Ideal.Quotient.mk _) := by
        rw [hQc, Ideal.mem_comap]
        exact hπP
      exact hm
    have hφu : IsUnit (φ (quotientStalkImage _ Q (⟨c.π₀, c.chartRing_le_fractionChart hc.πA⟩ : c.fractionChart))) :=
      (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.isUnitIn_coe_iff _).1 (by rw [hφρ _ hπO]; exact hU)
    let eφ := RingEquiv.ofBijective φ hφ
    have h2 : IsUnit (eφ.symm (eφ (quotientStalkImage _ Q (⟨c.π₀, c.chartRing_le_fractionChart hc.πA⟩ : c.fractionChart)))) := hφu.map eφ.symm
    rw [RingEquiv.symm_apply_apply] at h2
    exact (IsLocalRing.mem_maximalIdeal _).1 hq h2
  obtain ⟨V, hV, hVT⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.exists_isValuationSubalgebra_dominates (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) hTloc
  set V' := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.CompositeSubalgebraImage.compositeSubalgebra h.O h.ρ V with hV'
  have hV'loc : IsLocalSubalgebra V' := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.CompositeSubalgebraImage.isLocalSubalgebra_compositeSubalgebra h.O h.ρ h.res.2 hV
  have hmemV' : ∀ (y : h.O), h.ρ y ∈ V → (y : K) ∈ V' := fun y hyV =>
    (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.CompositeSubalgebraImage.mem_compositeSubalgebra h.O h.ρ).2 ⟨y, hyV, rfl⟩
  have hAV' : c.A ≤ V' := fun a ha => hmemV' ⟨a, hc.leO ha⟩ (hVT.1 (hAT a ha _))
  obtain ⟨RA, ⟨hRA, hdA⟩, -⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms p).centre hV'loc hAV'
  have hRAT : ∀ r : h.O, (r : K) ∈ RA → h.ρ r ∈ T := by
    intro r hr
    obtain ⟨a, ha, b, hb, hbu, hrab⟩ := ((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms p).spec_iff.1 hRA).2.2 r hr
    have hbV' : IsUnitIn V' b := ⟨hdA.1 hbu.1, hbu.2.1, hdA.1 hbu.2.2⟩
    have hbO : b ∈ h.O := hc.leO hb
    have hbV : IsUnitIn V (h.ρ ⟨b, hbO⟩) := isUnitIn_residueMap_of_isUnitIn_compositeSubalgebra (x := ⟨b, hbO⟩) hbV'
    have hbT : IsUnitIn T (h.ρ ⟨b, hbO⟩) := by
      by_contra hn
      exact (hVT.2 ⟨hAT b hb hbO, hn⟩).2 hbV
    have hrb : r * ⟨b, hbO⟩ = ⟨a, hc.leO ha⟩ := Subtype.ext (by
      change (r : K) * b = a
      rw [hrab, div_mul_cancel₀ _ hbu.2.1])
    have hρr : h.ρ r = h.ρ ⟨a, hc.leO ha⟩ * (h.ρ ⟨b, hbO⟩)⁻¹ := by
      rw [← hrb, map_mul, mul_inv_cancel_right₀ hbT.2.1]
    rw [hρr]
    exact mul_mem (hAT a ha _) hbT.2.2
  have key : ∀ (x : h.O) (RY : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K), RY ∈ h.Wa → RY ≤ h.O →
      (x : K) ∈ pullback h.F.X h.F.π RY → (∀ y : h.O, (y : K) ∈ RY → h.ρ y ∈ T) →
      h.ρ x ∈ spanIn T {h.ρ ⟨c.π₀, hπO⟩} := by
    intro x RY hRY hRYO hx hρY
    have hYV : RY ≤ V' := fun y hy => hmemV' ⟨y, hRYO hy⟩ (hVT.1 (hρY ⟨y, hRYO hy⟩ hy))
    obtain ⟨B, -, hRYB, hBW⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.varietyProperties p).pt hWv hRY
    have hBV : B ≤ V' := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.le_of_mem_spec hRYB).trans hYV
    obtain ⟨RB, ⟨hRB, hdB⟩, -⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms p).centre hV'loc hBV
    have hEq : RB = RA := (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.varietyProperties p).dom_eq hWv (hBW hRB) (hc.inWa hRA) hV'loc hdB hdA
    have hle : RY ≤ RB :=
      le_of_isLocalizationOf_of_dominates ((Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.ToricExtensionProperties.chartAxioms p).spec_iff.1 hRYB).2 (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.le_of_mem_spec hRB) hdB hYV
    have hxA : (x : K) ∈ pullback h.F.X h.F.π RA := hEq ▸ coherentIdeal_subset_of_le hWv hIdl hRY (hBW hRB) hle hx
    rw [hc.πgen RA hRA] at hxA
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 hxA
    have hrO : (r : K) ∈ h.O := by
      obtain ⟨y, -, hy⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.CompositeSubalgebraImage.mem_compositeSubalgebra h.O h.ρ).1 (hdA.1 r.2)
      rw [← hy]
      exact y.2
    have hxr : x = ⟨r, hrO⟩ * ⟨c.π₀, hπO⟩ := Subtype.ext (by
      change (x : K) = r * c.π₀
      rw [← hr]; rfl)
    refine Submodule.mem_span_singleton.2 ⟨⟨h.ρ ⟨r, hrO⟩, hRAT _ r.2⟩, ?_⟩
    rw [hxr, map_mul]
    rfl
  intro h1
  have hsub : ∀ f ∈ {f | ∃ S ∈ h.FH.X, Dominates T S ∧ f ∈ h.FH.π S},
      f ∈ (Submodule.span T {h.ρ ⟨c.π₀, hπO⟩} : Submodule T h.KH) := by
    rintro f ⟨S, hS, hdS, hf⟩
    rw [h.hfr.2.1 S hS] at hf
    unfold pullbackAlong spanIn at hf
    change f ∈ Submodule.span S _ at hf
    induction hf using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨x, RY, hRY, hRYO, hx, hρY, rfl⟩ := hz
      exact key x RY hRY hRYO hx fun y hy => hdS.1 (hρY y hy)
    | zero => exact zero_mem _
    | add x y _ _ a b => exact add_mem a b
    | smul s x _ a => exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.LocalSubalgebra.mul_mem_span (hdS.1 s.2) a
  have h2 : (1 : h.KH) ∈ (Submodule.span T {h.ρ ⟨c.π₀, hπO⟩} : Submodule T h.KH) := by
    unfold pullback spanIn at h1
    exact (Submodule.span_le.2 hsub) h1
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 h2
  have hr' : (r : h.KH) * h.ρ ⟨c.π₀, hπO⟩ = 1 := hr
  apply hnu
  refine ⟨hAT _ hc.πA _, right_ne_zero_of_mul_eq_one hr', ?_⟩
  rw [← eq_inv_of_mul_eq_one_left hr']
  exact r.2

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.UnitMultipleCoordinates
