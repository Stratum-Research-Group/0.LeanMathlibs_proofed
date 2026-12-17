import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianNormBoundConditions
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.SmallTranslations
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.DistinguishedPowerSeriesSpan
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithGeneratorsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallRadiusBound
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussQuotientTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.TeichmullerSpanMembership
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.WittVectorAdicComplete
namespace Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.DistinguishedPowerSeriesSpanSupplement
section
open MvPowerSeries NNReal
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.untiltNorm_lt_one_iff (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (y : WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ y < 1 ↔ V.v (WittVector.constantCoeff y) < 1 := by
  refine ⟨fun hu => ?_, fun hv => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.untiltNorm_lt_one_of_v_constantCoeff_lt_one (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) hξ y hv⟩
  by_contra hv
  push Not at hv
  have hv1 : V.v (y.coeff 0) = 1 :=
    le_antisymm (V.le_one _) (by rwa [WittVector.constantCoeff_apply] at hv)
  obtain ⟨hT, hmul, hadd, -, -, hle1, -, -, -, -, hp⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  have h1 : y - WittVector.teichmuller p (y.coeff 0) ∈ Ideal.span {(p : WittVector p O)} := by
    rw [← WittVector.ker_constantCoeff, RingHom.mem_ker, map_sub, WittVector.constantCoeff_apply,
      WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero, sub_self]
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 h1
  have e : WittVector.teichmuller p (y.coeff 0) = y + -(z * p) := by rw [hz]; ring
  have h2 := hadd y (-(z * p))
  rw [← e, hT, hv1, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.DistinguishedPowerSeries.untiltNorm_neg V hξ, hmul] at h2
  have h3 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ z * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (p : WittVector p O) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) (hle1 z)) hp
  exact absurd h2 (not_le.2 (max_lt hu h3))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.isPointLift_comp_and_memUntiltPolydisc (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S)
    (j : S →+* WittVector p O) (τ₀ : Fin n → O)
    (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ₀) (J : S →+* MvPowerSeries (Fin n) (WittVector p O)) (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C j J)
    (r : Fin n → ℝ) (ε : Fin n → O)
    (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O) (hψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V ε ψ)
    (hε : ∀ i, (V.v (ε i) : ℝ) < r i) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C (ψ.toRingHom.comp J) τ₀ ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ((ψ.toRingHom.comp J) (C.equation p)) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MemUntiltPolydisc (V := V) C j (ψ.toRingHom.comp J) r := by
  have hL' := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.isPointLift_comp_powerSeriesExtension V (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.wittIsAdicComplete V) C j τ₀ J hG ψ hψ hL
  have hd' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ((ψ.toRingHom.comp J) (C.equation p)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished V n S C _ τ₀ hL'
  refine ⟨hL', hd', fun s => ?_, fun i => ?_⟩
  · have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.untiltNorm_map_sub_constantCoeff_le_ballRadius (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) hd' hψ (J s)
    rw [hG.1 s] at h1
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DistinguishedPowerSeriesSpan.untiltNorm_lt_one_iff V hd' _).1 (lt_of_le_of_lt h1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.ballRadius_lt_one V hψ.1))
  · have e : (ψ.toRingHom.comp J) (C.coord i) - j (C.coord i) = j (C.logCoordOrOne i) * WittVector.teichmuller p (ε i) := by
      show ψ (J (C.coord i)) - _ = _
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.powerSeriesExtension_coord_eq C j J hG ψ hψ i]; ring
    obtain ⟨hT, hmul, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hd'
    rw [e, hmul, hT]
    have hpos := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.untiltNorm_pos_nu V (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) hd' C j τ₀ hL i
    push_cast
    rw [mul_comm (r i)]
    exact mul_lt_mul_of_pos_left (hε i) (by exact_mod_cast hpos)

end

end Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.DistinguishedPowerSeriesSpanSupplement
