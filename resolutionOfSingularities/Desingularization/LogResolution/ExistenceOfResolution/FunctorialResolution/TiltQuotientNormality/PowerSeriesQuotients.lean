import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartRefinement.ExtendedCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.LiftSituation
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalQuotient.LocalRingQuotient
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltQuotientNormality.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltQuotientNormality.PowerSeriesQuotients
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing TrivSqZeroExt

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltQuotientNormality.not_isUnit_of_isDistinguished (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) : ¬ IsUnit ξ := by
  intro hu
  have hL := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isLocalRing_quotient_distinguished Vp ξ hξ
  have htop : Ideal.span {ξ} = ⊤ := Ideal.span_singleton_eq_top.2 hu
  have h0 : (1 : WittVector p O ⧸ Ideal.span {ξ}) = 0 := by
    rw [← map_one (Ideal.Quotient.mk (Ideal.span {ξ})), Ideal.Quotient.eq_zero_iff_mem, htop]
    trivial
  exact one_ne_zero h0

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltQuotientNormality.constantCoeff_powerSeriesEval {n : ℕ} {S : Type u} [CommRing S] (Jg : S →+* MvPowerSeries (Fin n) (WittVector p O))
    (ρ : WittVector p O) (s : S) :
    MvPowerSeries.constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg ρ s) = MvPowerSeries.constantCoeff (Jg s) := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom,
    RingHom.comp_apply, MvPowerSeries.coeff_rescale]
  simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltQuotientNormality.isLocalRing_powerSeriesQuotient (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) {j : χ.S →+* WittVector p O}
    {Jg : χ.S →+* MvPowerSeries (Fin χ.n) (WittVector p O)} (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j) (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension χ.C j Jg)
    (ρ : WittVector p O) : IsLocalRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledQuotient Jg ρ (χ.C.equation p)) := by
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleChartRefinement.isLocalRing_wittVector Vp
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalQuotient.isLocalRing_quotient_of_le_maximalIdeal
  rw [Ideal.span_le, Set.singleton_subset_iff]
  show _ ∈ maximalIdeal _
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltQuotientNormality.constantCoeff_powerSeriesEval,
    hG.1]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltQuotientNormality.not_isUnit_of_isDistinguished Vp hj.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltQuotientNormality.quotient_normal_of_normal_domain (p : ℕ) [Fact p.Prime] (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltQuotientNormality.PowerSeriesQuotientNormalDomain.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.RescaledQuotientNormalLocal.{u} p := by
  intro Tr κ Er U x U0 χ M AA gv τ Tl g hx hoi O _ _ _ Vp χ' j' hU φ0 j Jg hL
  obtain ⟨hD, hN⟩ := h Tr κ Er U x U0 χ M AA gv τ Tl g hx hoi O Vp χ' j' hU φ0 j Jg hL
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hj, -, hG, -⟩ := hL
  exact ⟨hD, hN, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltQuotientNormality.isLocalRing_powerSeriesQuotient Vp χ hj hG _⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltQuotientNormality.PowerSeriesQuotients
