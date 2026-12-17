import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationChartRegularity.ChartReductionBirational
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationChartRegularity.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationChartRegularity.FromFractionFieldMap
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.BaseLiftAway
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.RegularLocalization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.EquationNonzero
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.OpenImmersionOffCenter
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.RegularChartLocalization
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityAtChartPrime.CancellationOfDvrs
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityAtChartPrime.DvrDomination
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.ZeroSectionRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.EtaleDeformations
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.LocalTorsorMaps
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedOfRegular
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.FromValuations
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.natural_point_regularity_of_valuations {p : ℕ} [Fact p.Prime] (hV : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.DeformationValuationsAgree.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationChartRegularity.DeformationPointwiseFractions.{u} p := by
  intro sB Bs s X ρ hO hMC hEq χ L γ hχ hχo χB LB γB hχB hχBo B hf hZ S₁ _ G₀ g₀ hg _ T hT1 hψ
  have hVal := hV sB Bs s X ρ hO hMC hEq χ L γ hχ hχo χB LB γB hχB hχBo B hf hZ S₁ G₀ g₀ hg T hT1 hψ
  obtain ⟨f, hf1, hf2⟩ := hf
  have : IsDomain (χ.S ⧸ Ideal.span {χ.C.equation p}) := hχ.2.1
  have := hχo
  have := hχBo
  obtain ⟨hinj, hfr⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationChartRegularity.chartReductionMapBirational p sB Bs s X ρ hO χ L γ hχ hχo χB LB γB hχB hχBo f hf2
  obtain ⟨-, hπ, ⟨U, hU, hiso⟩, -⟩ := hO
  have := hiso
  have hsp := hχ.2.2.2.2.1
  have hψ' : ∀ sB, T (B.L.Φ sB) = algebraMap _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.baseLiftAway G₀ g₀ sB) := fun sB => by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.baseLiftAway_apply]; exact hψ sB
  have hfΦ : ∀ c, f (Ideal.Quotient.mk _ c) = Ideal.Quotient.mk _ (B.L.Φ c) := fun c => RingHom.congr_fun hf1 c
  have hbir : ∀ z : χ.S, ∃ a c : χB.S, Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (B.L.Φ c) ≠ 0 ∧
      Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (B.L.Φ c) * Ideal.Quotient.mk _ z =
        Ideal.Quotient.mk _ (B.L.Φ a) := by
    intro z
    obtain ⟨a, c, hc, h⟩ := hfr (Ideal.Quotient.mk _ z)
    obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨c', rfl⟩ := Ideal.Quotient.mk_surjective c
    refine ⟨a', c', ?_, ?_⟩
    · rw [← hfΦ]; exact fun h0 => hc (hinj (h0.trans (map_zero f).symm))
    · rw [← hfΦ, ← hfΦ]; exact h
  have hoff : ∀ (u : Ideal (χ.S ⧸ Ideal.span {χ.C.equation p})) [u.IsPrime],
      Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i) ∉ u → ∀ z : χ.S, ∃ a c : χB.S,
        Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (B.L.Φ c) ∉ u ∧
        Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (B.L.Φ c) * Ideal.Quotient.mk _ z =
          Ideal.Quotient.mk _ (B.L.Φ a) := by
    intro u _ hzu z
    obtain ⟨a, c, hc, h⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.chart_birational_of_isIso_off_support X Bs.X ρ hπ U hU χ χB hsp f hf2 u hzu (Ideal.Quotient.mk _ z)
    obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨c', rfl⟩ := Ideal.Quotient.mk_surjective c
    refine ⟨a', c', ?_, ?_⟩
    · rw [← hfΦ]; exact hc
    · rw [← hfΦ, ← hfΦ]; exact h
  have hreg := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.isRegularLocalRing_localization_of_deformation G₀ g₀ hg (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.equation_ne_zero_in_localization χ.C hZ) (fun u _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.isRegularLocalRing_chart_localization X χ u)
  have hxα := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NaturalChartLift.monomial_ne_zero_of_span_eq X χ hsp
  have hti : ∀ i ∈ χ.C.xs, Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (χ.C.coord i) ≠ 0 := by
    intro i hi h0
    obtain ⟨q, hq⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.coordinate_dvd_monomial (C := χ.C) i hi
    apply hxα
    rw [hq, map_mul, h0, zero_mul]
  have htu : ∀ (u : Ideal (χ.S ⧸ Ideal.span {χ.C.equation p})) [u.IsPrime],
      Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i) ∉ u →
      ∀ i ∈ χ.C.xs, Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (χ.C.coord i) ∉ u := by
    intro u _ hzu i hi h0
    obtain ⟨q, hq⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.coordinate_dvd_monomial (C := χ.C) i hi
    apply hzu
    rw [hq, map_mul]
    exact u.mul_mem_right _ h0
  refine ⟨fun z u _ => ?_, fun i hi => ⟨?_, fun u hu => ?_⟩⟩
  · by_cases hzu : Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i) ∈ u
    · have hRL := hreg u
      have : IsNoetherianRing (Localization.AtPrime (u.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G₀ g₀ hg))) := hRL.toIsNoetherian
      have : IsIntegrallyClosed (Localization.AtPrime (u.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G₀ g₀ hg))) :=
        _root_.Desingularization.SemistableReduction.SchemeModels.IntegrallyClosedOfRegular.isIntegrallyClosed_of_isRegularLocalRing _
      obtain ⟨x, y, hy, hxy⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityAtChartPrime.exists_mul_eq_of_forall_dvr_dominating_localizationAtPrime (u.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G₀ g₀ hg)) (T z)
        (fun W hW h1 h2 => (hVal u hzu W hW h1 h2).1 z)
      obtain ⟨a, c, hc, h⟩ := hbir z
      exact ⟨x, y, hy, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.restrictionAway_eq_mul_of_fraction_relation G₀ g₀ hg T hT1 hψ' a c z hc h x y hxy, hxy⟩
    · obtain ⟨a, c, hc, h⟩ := hoff u hzu z
      refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.baseLiftAway G₀ g₀ a, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.baseLiftAway G₀ g₀ c, ?_, ?_, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.map_mul_baseLiftAway_eq G₀ g₀ T hT1 hψ' a c z h⟩
      · rw [Ideal.mem_comap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.restrictionAway_baseLiftAway]; exact hc
      · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.restrictionAway_baseLiftAway, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.restrictionAway_baseLiftAway, h]
  · intro h0
    have := congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G₀ g₀ hg) h0
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.restrictionAway_inclusion, map_zero] at this
    exact hti i hi this
  · by_cases hzu : Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i) ∈ u
    · have hRL := hreg u
      have : IsNoetherianRing (Localization.AtPrime (u.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G₀ g₀ hg))) := hRL.toIsNoetherian
      have : IsIntegrallyClosed (Localization.AtPrime (u.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G₀ g₀ hg))) :=
        _root_.Desingularization.SemistableReduction.SchemeModels.IntegrallyClosedOfRegular.isIntegrallyClosed_of_isRegularLocalRing _
      obtain ⟨a, c, hc, h⟩ := hbir (χ.C.coord i)
      have hT0 : T (χ.C.coord i) ≠ 0 := by
        intro h0
        have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.map_mul_baseLiftAway_eq G₀ g₀ T hT1 hψ' a c _ h
        rw [h0, zero_mul, eq_comm, map_eq_zero_iff _ (IsFractionRing.injective _ _)] at h1
        have h2 := congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G₀ g₀ hg) h1
        rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.restrictionAway_baseLiftAway, map_zero, ← h] at h2
        exact mul_ne_zero hc (hti i hi) h2
      have hι0 : algebraMap _ (FractionRing (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀)))
          (algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))
            (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) (G₀.ι₁ (χ.C.coord i)))) ≠ 0 := by
        rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
        intro h0
        have := congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G₀ g₀ hg) h0
        rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.restrictionAway_inclusion, map_zero] at this
        exact hti i hi this
      obtain ⟨x, y, hy, hx, hxy⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.RegularityAtChartPrime.exists_mul_eq_mul_not_mem_of_forall_dvr (u.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.ZeroSectionRestriction.awayToQuotient G₀ g₀ hg)) (T (χ.C.coord i))
        (algebraMap _ (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))
          (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) (G₀.ι₁ (χ.C.coord i)))) hT0 hι0 (fun W hW h1 h2 => by
          have hv := (hVal u hzu W hW h1 h2).2 i hi
          have hne := (Valuation.ne_zero_iff W.valuation).2 hι0
          have h1' : W.valuation (T (χ.C.coord i) / algebraMap _ _ (algebraMap _
              (Localization.Away (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) g₀))
              (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) (G₀.ι₁ (χ.C.coord i))))) = 1 := by
            rw [map_div₀, hv, div_self hne]
          exact ⟨(W.valuation_le_one_iff _).1 (le_of_eq h1'),
            (W.valuation_le_one_iff _).1 (by rw [map_inv₀, h1', inv_one])⟩)
      exact ⟨x, y, hy, hx, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.restrictionAway_eq_of_fraction_relation G₀ g₀ hg T hT1 hψ' a c _ hc (hti i hi) h x y hxy, hxy⟩
    · obtain ⟨a, c, hc, h⟩ := hoff u hzu (χ.C.coord i)
      have ht := htu u hzu i hi
      refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.baseLiftAway G₀ g₀ a, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.baseLiftAway G₀ g₀ c * algebraMap _ _ (Ideal.Quotient.mk (Ideal.span {G₀.FFn}) (G₀.ι₁ (χ.C.coord i))),
        ?_, ?_, ?_, ?_⟩
      · rw [Ideal.mem_comap, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.restrictionAway_baseLiftAway, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.restrictionAway_inclusion]
        exact fun hm => (hu.mem_or_mem hm).elim hc ht
      · rw [Ideal.mem_comap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.restrictionAway_baseLiftAway, ← h]
        exact fun hm => (hu.mem_or_mem hm).elim hc ht
      · rw [map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.restrictionAway_baseLiftAway, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.restrictionAway_baseLiftAway, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.restrictionAway_inclusion, h]
      · rw [map_mul, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.map_mul_baseLiftAway_eq G₀ g₀ T hT1 hψ' a c _ h]
        ring

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeformationPointRegularity.FromValuations
