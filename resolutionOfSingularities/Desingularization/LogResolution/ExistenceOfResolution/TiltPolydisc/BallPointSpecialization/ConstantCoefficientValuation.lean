import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PairedPolydiscPoints
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.TeichmullerRescaling
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.TeichmullerLift
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesAdicLimit.PowerSeriesAdicLimit
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.MaxSeminormTiltBound
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointOfChartTilt
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallRadiusBound
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartMapUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussQuotientTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.ConstantCoefficientValuation
section
open NNReal
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.isDistinguished_p : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (p : WittVector p O) :=
  ⟨0, 1, by simp, isUnit_one, by rw [WittVector.teichmuller_zero, zero_add, mul_one]⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.untiltNorm_p_eq_val_constantCoeff (x : WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (p : WittVector p O) x = V.v ((WittVector.constantCoeff : WittVector p O →+* O) x) := by
  obtain ⟨hT, -, -, -, -, -, hcg, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.isDistinguished_p V)
  obtain ⟨y, hy⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.exists_eq_p_mul_of_constantCoeff_eq_zero
    (x - WittVector.teichmuller p ((WittVector.constantCoeff : WittVector p O →+* O) x))
    (by rw [map_sub, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.constantCoeff_teichmuller, sub_self])
  rw [hcg x (WittVector.teichmuller p ((WittVector.constantCoeff : WittVector p O →+* O) x))
    (Ideal.mem_span_singleton'.2 ⟨y, by rw [hy, mul_comm]⟩), hT]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.mk_eq_of_constantCoeff_eq {x y : WittVector p O}
    (h : (WittVector.constantCoeff : WittVector p O →+* O) x
      = (WittVector.constantCoeff : WittVector p O →+* O) y) :
    Ideal.Quotient.mk (Ideal.span {(p : WittVector p O)}) x = Ideal.Quotient.mk _ y := by
  rw [Ideal.Quotient.eq]
  obtain ⟨z, hz⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.exists_eq_p_mul_of_constantCoeff_eq_zero (x - y) (by rw [map_sub, h, sub_self])
  exact Ideal.mem_span_singleton'.2 ⟨z, by rw [hz, mul_comm]⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.constantCoeff_eq_of_mk_eq {x y : WittVector p O}
    (h : Ideal.Quotient.mk (Ideal.span {(p : WittVector p O)}) x = Ideal.Quotient.mk _ y) :
    (WittVector.constantCoeff : WittVector p O →+* O) x
      = (WittVector.constantCoeff : WittVector p O →+* O) y := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton'] at h
  obtain ⟨z, hz⟩ := h
  have := congrArg (WittVector.constantCoeff : WittVector p O →+* O) hz
  rw [map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.constantCoeff_p_eq_zero, mul_zero, map_sub] at this
  exact sub_eq_zero.1 this.symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.val_pos_of_ne_zero {a : O} (ha : a ≠ 0) : 0 < V.v a := pos_iff_ne_zero.2 fun h => ha (V.eq_zero _ h)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.val_constantCoeff_sub_lt_one {n : ℕ} {ε : Fin n → O}
    {ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O}
    (hψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V ε ψ) (F : MvPowerSeries (Fin n) (WittVector p O)) :
    V.v ((WittVector.constantCoeff : WittVector p O →+* O) (ψ F)
      - (WittVector.constantCoeff : WittVector p O →+* O) (MvPowerSeries.constantCoeff F)) < 1 := by
  have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.untiltNorm_map_sub_constantCoeff_le_ballRadius (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.isDistinguished_p V) hψ F
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.untiltNorm_p_eq_val_constantCoeff, map_sub] at h
  exact lt_of_le_of_lt h (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.ballRadius_lt_one V hψ.1)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.distinguishedPowerSeries_zero_zero {n : ℕ} :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries (p := p) (n := n) (0 : O) (0 : MvPowerSeries (Fin n) (WittVector p O))
      = algebraMap (WittVector p O) _ (p : WittVector p O) := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.val_constantCoeff_sub_lt_of_le {n : ℕ} (f : MvPowerSeries (Fin n) (WittVector p O)) (a : O) (ha : a ≠ 0)
    (hb : ∀ ε ψ, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V ε ψ → V.v ((WittVector.constantCoeff : WittVector p O →+* O) (ψ f)) ≤ V.v a)
    {ε : Fin n → O} {ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O}
    (hψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V ε ψ) :
    V.v ((WittVector.constantCoeff : WittVector p O →+* O) (ψ f)
      - (WittVector.constantCoeff : WittVector p O →+* O) (MvPowerSeries.constantCoeff f)) < V.v a := by
  have hw := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.windowLemmaUnitBall V n 0 0 f a (by simp) ha (fun ε ψ hψ => by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.distinguishedPowerSeries_zero_zero, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.untiltNorm_p_eq_val_constantCoeff]; exact hb ε ψ hψ)
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.distinguishedPowerSeries_zero_zero] at hw
  obtain ⟨g, k, hgk⟩ := Ideal.mem_span_pair.1 hw
  have e1 : (WittVector.constantCoeff : WittVector p O →+* O) (ψ f)
      = (WittVector.constantCoeff : WittVector p O →+* O) (ψ g) * a := by
    rw [← hgk, map_add, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_self,
      RingHom.id_apply, RingHom.id_apply, map_add, map_mul, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.constantCoeff_teichmuller, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.constantCoeff_p_eq_zero, mul_zero,
      add_zero]
  have hc : ∀ c : WittVector p O,
      MvPowerSeries.constantCoeff (algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) c)
        = c := fun c => by
    rw [← MvPowerSeries.c_eq_algebraMap]; exact MvPowerSeries.constantCoeff_C c
  have e2 : (WittVector.constantCoeff : WittVector p O →+* O) (MvPowerSeries.constantCoeff f)
      = (WittVector.constantCoeff : WittVector p O →+* O) (MvPowerSeries.constantCoeff g) * a := by
    rw [← hgk, map_add, map_mul, map_mul, hc, hc, map_add, map_mul, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.constantCoeff_teichmuller,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.constantCoeff_p_eq_zero, mul_zero, add_zero]
  rw [e1, e2, ← sub_mul, map_mul]
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.val_constantCoeff_sub_lt_one V hψ g
  have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.val_pos_of_ne_zero V ha
  calc V.v ((WittVector.constantCoeff : WittVector p O →+* O) (ψ g)
          - (WittVector.constantCoeff : WittVector p O →+* O) (MvPowerSeries.constantCoeff g)) * V.v a
        < 1 * V.v a := mul_lt_mul_of_pos_right h1 h2
    _ = V.v a := one_mul _
end

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.ConstantCoefficientValuation
