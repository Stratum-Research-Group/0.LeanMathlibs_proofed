import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.BallStability
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.NormSets
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.UntiltNormConstantTerm
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.constantCoeff_of_distinguished {ξ : WittVector p O} (a : O) (w : WittVector p O)
    (h : ξ = WittVector.teichmuller p a + (p : WittVector p O) * w) : WittVector.constantCoeff ξ = a := by
  rw [h, map_add, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul, add_zero]
  exact WittVector.teichmuller_coeff_zero p a

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.untiltNorm_lt_one_iff_constantCoeff (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp) (ξ : WittVector p O) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ)
    (x : WittVector p O) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ x < 1 ↔ Vp.v (WittVector.constantCoeff x) < 1 := by
  obtain ⟨c, hc⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.sharpSurjectiveOfAlgClosed Vp hAC ξ hξ x
  have hcong := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp ξ hξ).2.2.2.2.2.2.1 x (WittVector.teichmuller p c) hc
  rw [hcong, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp ξ hξ).1 c]
  obtain ⟨a, w, ha, -, hξe⟩ := hξ
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp hc
  have h0 : WittVector.constantCoeff x = c + WittVector.constantCoeff z * a := by
    have := congrArg WittVector.constantCoeff hz
    have hT0 : WittVector.constantCoeff (WittVector.teichmuller p c) = c :=
      WittVector.teichmuller_coeff_zero p c
    rw [map_mul, map_sub, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.constantCoeff_of_distinguished a w hξe, hT0] at this
    rw [this]; ring
  have hza : Vp.v (WittVector.constantCoeff z * a) < 1 := by
    rw [map_mul]
    calc _ ≤ 1 * Vp.v a := mul_le_mul_of_nonneg_right (Vp.le_one _) zero_le
      _ < 1 := by rw [one_mul]; exact ha
  rw [h0]
  constructor
  · intro hc1
    exact Vp.v.map_add_lt hc1 hza
  · intro hx
    have : c = (c + WittVector.constantCoeff z * a) + -(WittVector.constantCoeff z * a) := by ring
    rw [this]
    exact Vp.v.map_add_lt hx (by rw [Valuation.map_neg]; exact hza)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.specMap_closedPoint_eq_of_sameCentre (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p)
    (j j' : χ.S →+* WittVector p O) (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j) (hj' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j') (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp j j') :
    haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isLocalRing_quotient_distinguished Vp _ hj.2
    haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isLocalRing_quotient_distinguished Vp _ hj'.2
    (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ j))).base (IsLocalRing.closedPoint _) =
      (Spec.map (CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ j'))).base (IsLocalRing.closedPoint _) := by
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isLocalRing_quotient_distinguished Vp _ hj.2
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isLocalRing_quotient_distinguished Vp _ hj'.2
  refine PrimeSpectrum.ext ?_
  ext y
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
  show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ j (Ideal.Quotient.mk _ s) ∈ IsLocalRing.maximalIdeal _ ↔
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom χ j' (Ideal.Quotient.mk _ s) ∈ IsLocalRing.maximalIdeal _
  rw [IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isUnit_iff_quotientNorm_eq_one Vp _ hj.2, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isUnit_iff_quotientNorm_eq_one Vp _ hj'.2, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.untiltQuotientHom_mk,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mk, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.quotientUntiltNorm_mk]
  have e1 : ∀ (ξ : WittVector p O) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) (x : WittVector p O),
      ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp ξ x = 1 ↔ Vp.v (WittVector.constantCoeff x) < 1 := fun ξ hξ x => by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.untiltNorm_lt_one_iff_constantCoeff Vp hAC ξ hξ x]
    exact ⟨fun h => lt_of_le_of_ne (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_le_one _ _ _) h, ne_of_lt⟩
  rw [e1 _ hj.2, e1 _ hj'.2]
  have hd := hS s
  rw [map_sub] at hd
  constructor
  · intro h
    have : WittVector.constantCoeff (j' s) =
        (WittVector.constantCoeff (j' s) - WittVector.constantCoeff (j s)) +
          WittVector.constantCoeff (j s) := by ring
    rw [this]; exact Vp.v.map_add_lt hd h
  · intro h
    have : WittVector.constantCoeff (j s) =
        WittVector.constantCoeff (j' s) +
          -(WittVector.constantCoeff (j' s) - WittVector.constantCoeff (j s)) := by ring
    rw [this]; exact Vp.v.map_add_lt h (by rw [Valuation.map_neg]; exact hd)

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.UntiltNormConstantTerm
