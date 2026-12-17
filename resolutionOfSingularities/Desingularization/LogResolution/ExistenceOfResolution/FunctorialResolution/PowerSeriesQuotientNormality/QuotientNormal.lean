import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.LiftSituation
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.CompleteIntegralClosure
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.GaussNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.IntegralClosureOfQuotient
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.QuotientDomain
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltQuotientNormality.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltQuotientNormality.PowerSeriesQuotients
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussQuotientTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianNormBound
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.QuotientNormal

universe u

section

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.rankOneNormOfDistinguished (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.RankOneNorm (WittVector p O ⧸ Ideal.span {ξ}) where
  value := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm Vp ξ
  value_mul := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltRingNorm_mul Vp ξ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) hξ
  value_add_le_max := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltRingNorm_add_le_max Vp ξ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) hξ
  value_eq_zero_iff := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltRingNorm_eq_zero_iff Vp ξ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) hξ
  value_le_one := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltRingNorm_le_one Vp ξ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) hξ
  value_one := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.untiltRingNorm_one Vp ξ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) hξ
  dvd_of_value_le := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.exists_eq_mul_of_untiltRingNorm_le Vp ξ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) hξ

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.isDomain_and_isIntegrallyClosed_quotient (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S]
    (Jg : S →+* MvPowerSeries (Fin n) (WittVector p O)) (ρ : WittVector p O) (E : S)
    (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (MvPowerSeries.constantCoeff (Jg E))) :
    IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledQuotient Jg ρ E) ∧ IsIntegrallyClosed (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledQuotient Jg ρ E) := by
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.isDomain_of_perfectCompleteValuation Vp
  have hF : MvPowerSeries.constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.rescaledSeriesHom Jg ρ E) = MvPowerSeries.constantCoeff (Jg E) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltQuotientNormality.constantCoeff_powerSeriesEval Jg ρ E
  have hξ0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonomialSubstitution.ne_zero_of_isDistinguished Vp hd
  haveI : IsDomain (WittVector p O ⧸ Ideal.span {MvPowerSeries.constantCoeff (Jg E)}) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldNorm.isDomain Vp _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) hd
  exact ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.isDomain_quotient_span hF hξ0, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.isIntegrallyClosed_quotient_span hF hξ0 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.homogeneousCompletelyIntegrallyClosed_of_rankOneNorm (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.rankOneNormOfDistinguished Vp hd))⟩

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.powerSeries_quotient_domain_normal (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltQuotientNormality.PowerSeriesQuotientNormalDomain.{u} p := by
  intro Tr κ Er U x U0 χ M AA gv τ Tl g hx hoi O _ _ _ Vp χ' j' hU φ0 j Jg hL
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hj, -, hG, -⟩ := hL
  have hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (MvPowerSeries.constantCoeff (Jg (χ.C.equation p))) := by rw [hG.1]; exact hj.2
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.isDomain_and_isIntegrallyClosed_quotient Vp Jg _ _ hd

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.powerSeries_quotient_normal (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LiftAlongTower.RescaledQuotientNormalLocal.{u} p := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltQuotientNormality.quotient_normal_of_normal_domain p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.powerSeries_quotient_domain_normal p)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientNormality.QuotientNormal
