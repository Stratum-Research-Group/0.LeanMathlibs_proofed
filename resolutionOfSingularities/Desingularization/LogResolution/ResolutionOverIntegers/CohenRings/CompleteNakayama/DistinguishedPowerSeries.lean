import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.PolyradiusRescaling
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.TiltReesPrimes
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussQuotientTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallRadiusBound
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.TiltChartPoints
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart NNReal
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable (V : PerfectCompleteValuation p O)

theorem isDistinguished_p : IsDistinguished V (p : WittVector p O) :=
  ⟨0, 1, by simp, isUnit_one, by rw [WittVector.teichmuller_zero, zero_add, mul_one]⟩

theorem untiltNorm_p (x : WittVector p O) :
    untiltNorm V (p : WittVector p O) x = V.v ((WittVector.constantCoeff : WittVector p O →+* O) x) := by
  obtain ⟨hT, -, -, -, -, -, hcg, -⟩ := ChartDistanceProperties.untiltNormIsValuation V _ (isDistinguished_p V)
  obtain ⟨y, hy⟩ := PowerSeriesReductionMap.exists_eq_p_mul_of_constantCoeff_eq_zero
    (x - WittVector.teichmuller p ((WittVector.constantCoeff : WittVector p O →+* O) x))
    (by rw [map_sub, PowerSeriesReductionMap.constantCoeff_teichmuller, sub_self])
  rw [hcg x (WittVector.teichmuller p ((WittVector.constantCoeff : WittVector p O →+* O) x))
    (Ideal.mem_span_singleton'.2 ⟨y, by rw [hy, mul_comm]⟩), hT]

theorem quotient_mk_eq_of_constantCoeff_eq {x y : WittVector p O}
    (h : (WittVector.constantCoeff : WittVector p O →+* O) x
      = (WittVector.constantCoeff : WittVector p O →+* O) y) :
    Ideal.Quotient.mk (Ideal.span {(p : WittVector p O)}) x = Ideal.Quotient.mk _ y := by
  rw [Ideal.Quotient.eq]
  obtain ⟨z, hz⟩ := PowerSeriesReductionMap.exists_eq_p_mul_of_constantCoeff_eq_zero (x - y) (by rw [map_sub, h, sub_self])
  exact Ideal.mem_span_singleton'.2 ⟨z, by rw [hz, mul_comm]⟩

theorem constantCoeff_eq_of_quotient_mk_eq {x y : WittVector p O}
    (h : Ideal.Quotient.mk (Ideal.span {(p : WittVector p O)}) x = Ideal.Quotient.mk _ y) :
    (WittVector.constantCoeff : WittVector p O →+* O) x
      = (WittVector.constantCoeff : WittVector p O →+* O) y := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton'] at h
  obtain ⟨z, hz⟩ := h
  have := congrArg (WittVector.constantCoeff : WittVector p O →+* O) hz
  rw [map_mul, PowerSeriesReductionMap.constantCoeff_p_eq_zero, mul_zero, map_sub] at this
  exact sub_eq_zero.1 this.symm

theorem v_pos_of_ne_zero {a : O} (ha : a ≠ 0) : 0 < V.v a := pos_iff_ne_zero.2 fun h => ha (V.eq_zero _ h)

theorem v_apply_sub_constantCoeff_lt_one {n : ℕ} {ε : Fin n → O}
    {ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O}
    (hψ : IsOpenUnitBallPoint V ε ψ) (F : MvPowerSeries (Fin n) (WittVector p O)) :
    V.v ((WittVector.constantCoeff : WittVector p O →+* O) (ψ F)
      - (WittVector.constantCoeff : WittVector p O →+* O) (MvPowerSeries.constantCoeff F)) < 1 := by
  have h := UnitBallSurjectivity.untiltNorm_map_sub_constantCoeff_le_ballRadius (ChartDistanceProperties.untiltNormIsValuation V) (isDistinguished_p V) hψ F
  rw [untiltNorm_p, map_sub] at h
  exact lt_of_le_of_lt h (UnitBallSurjectivity.ballRadius_lt_one V hψ.1)

theorem exists_v_lt_one_apply_sub_constantCoeff_eq_mul {n : ℕ} {ε : Fin n → O}
    {ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O}
    (hψ : IsOpenUnitBallPoint V ε ψ) :
    ∃ ϖ : O, V.v ϖ < 1 ∧ ∀ F : MvPowerSeries (Fin n) (WittVector p O),
      ∃ c : WittVector p O, ψ F - MvPowerSeries.constantCoeff F = WittVector.teichmuller p ϖ * c := by
  obtain ⟨ϖ, hϖ, hdiv⟩ : ∃ ϖ : O, V.v ϖ < 1 ∧ ∀ i, ϖ ∣ ε i := by
    rcases isEmpty_or_nonempty (Fin n) with hn | hn
    · exact ⟨0, by rw [map_zero]; exact zero_lt_one, fun i => (IsEmpty.false i).elim⟩
    · obtain ⟨i0, -, hi0⟩ :=
        Finset.exists_max_image Finset.univ (fun i => V.v (ε i)) Finset.univ_nonempty
      exact ⟨ε i0, hψ.1 i0, fun i => V.dvd_of_le _ _ (hi0 i (Finset.mem_univ i))⟩
  choose c hc using hdiv
  refine ⟨ϖ, hϖ, fun F => ?_⟩
  have h0 : MvPowerSeries.constantCoeff
      (F - MvPowerSeries.C (MvPowerSeries.constantCoeff F)) = 0 := by
    rw [map_sub, MvPowerSeries.constantCoeff_C, sub_self]
  obtain ⟨G, hG⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.exists_eq_sum_X_mul_of_constantCoeff_eq_zero _ h0
  refine ⟨∑ i, WittVector.teichmuller p (c i) * ψ (G i), ?_⟩
  have h2 := congrArg ψ hG
  rw [map_sub, Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.map_C, map_sum] at h2
  rw [h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, hψ.2 i, hc i, map_mul]; ring

theorem exists_v_lt_one_v_apply_sub_constantCoeff_le {n : ℕ} {ε : Fin n → O}
    {ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O}
    (hψ : IsOpenUnitBallPoint V ε ψ) :
    ∃ ϖ : O, V.v ϖ < 1 ∧ ∀ F : MvPowerSeries (Fin n) (WittVector p O),
      V.v ((WittVector.constantCoeff : WittVector p O →+* O) (ψ F)
        - (WittVector.constantCoeff : WittVector p O →+* O) (MvPowerSeries.constantCoeff F)) ≤ V.v ϖ := by
  obtain ⟨ϖ, hϖ, hF⟩ := exists_v_lt_one_apply_sub_constantCoeff_eq_mul V hψ
  refine ⟨ϖ, hϖ, fun F => ?_⟩
  obtain ⟨c, hc⟩ := hF F
  rw [← map_sub, hc, map_mul, PowerSeriesReductionMap.constantCoeff_teichmuller, map_mul]
  exact mul_le_of_le_one_right (by positivity) (V.le_one _)

theorem distinguishedPowerSeries_zero_zero {n : ℕ} :
    distinguishedPowerSeries (p := p) (n := n) (0 : O) (0 : MvPowerSeries (Fin n) (WittVector p O))
      = algebraMap (WittVector p O) _ (p : WittVector p O) := by
  simp [distinguishedPowerSeries]

theorem v_apply_sub_constantCoeff_lt_of_forall_le {n : ℕ} (f : MvPowerSeries (Fin n) (WittVector p O)) (a : O) (ha : a ≠ 0)
    (hb : ∀ ε ψ, IsOpenUnitBallPoint V ε ψ →
      V.v ((WittVector.constantCoeff : WittVector p O →+* O) (ψ f)) ≤ V.v a)
    {ε : Fin n → O}
    {ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O}
    (hψ : IsOpenUnitBallPoint V ε ψ) :
    V.v ((WittVector.constantCoeff : WittVector p O →+* O) (ψ f)
      - (WittVector.constantCoeff : WittVector p O →+* O) (MvPowerSeries.constantCoeff f)) < V.v a := by
  have hw := ChartDistanceProperties.windowLemmaUnitBall V n 0 0 f a (by simp) ha (fun ε ψ hψ => by
    rw [distinguishedPowerSeries_zero_zero, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, untiltNorm_p]; exact hb ε ψ hψ)
  rw [distinguishedPowerSeries_zero_zero] at hw
  obtain ⟨g, k, hgk⟩ := Ideal.mem_span_pair.1 hw
  have e1 : (WittVector.constantCoeff : WittVector p O →+* O) (ψ f)
      = (WittVector.constantCoeff : WittVector p O →+* O) (ψ g) * a := by
    rw [← hgk, map_add, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_self,
      RingHom.id_apply, RingHom.id_apply, map_add, map_mul, map_mul, PowerSeriesReductionMap.constantCoeff_teichmuller, PowerSeriesReductionMap.constantCoeff_p_eq_zero,
      mul_zero, add_zero]
  have hc : ∀ c : WittVector p O, MvPowerSeries.constantCoeff
      (algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) c) = c := fun c => by
    rw [← MvPowerSeries.c_eq_algebraMap]; exact MvPowerSeries.constantCoeff_C c
  have e2 : (WittVector.constantCoeff : WittVector p O →+* O) (MvPowerSeries.constantCoeff f)
      = (WittVector.constantCoeff : WittVector p O →+* O) (MvPowerSeries.constantCoeff g) * a := by
    rw [← hgk, map_add, map_mul, map_mul, hc, hc, map_add, map_mul, map_mul, PowerSeriesReductionMap.constantCoeff_teichmuller,
      PowerSeriesReductionMap.constantCoeff_p_eq_zero, mul_zero, add_zero]
  rw [e1, e2, ← sub_mul, map_mul]
  have h1 := v_apply_sub_constantCoeff_lt_one V hψ g
  have h2 := v_pos_of_ne_zero V ha
  calc V.v ((WittVector.constantCoeff : WittVector p O →+* O) (ψ g)
        - (WittVector.constantCoeff : WittVector p O →+* O) (MvPowerSeries.constantCoeff g)) * V.v a
        < 1 * V.v a := mul_lt_mul_of_pos_right h1 h2
    _ = V.v a := one_mul _
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.TiltChartPoints
