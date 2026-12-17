import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.ConstantCoefficientValuation
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.TeichmullerRescaling
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.TeichmullerLift
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.SmallTranslations
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithGeneratorsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartMapUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartMapUniquenessSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussQuotientTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.SpecializationMap
section
open NNReal
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S] {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.specialization (J : S →+* MvPowerSeries (Fin n) (WittVector p O))
    (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O) : S →+* O :=
  (WittVector.constantCoeff : WittVector p O →+* O).comp (ψ.toRingHom.comp J)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.specialization_apply (J : S →+* MvPowerSeries (Fin n) (WittVector p O))
    (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O) (s : S) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.specialization J ψ s = (WittVector.constantCoeff : WittVector p O →+* O) (ψ (J s)) := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.constantCoeff_teichmullerLift {τ : S →+* O} {j : S →+* WittVector p O} (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift C τ j) (s : S) :
    (WittVector.constantCoeff : WittVector p O →+* O) (j s) = τ s :=
  RingHom.congr_fun hj.1 s

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.specialization_coord {τ : S →+* O} {j : S →+* WittVector p O} (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift C τ j)
    {J : S →+* MvPowerSeries (Fin n) (WittVector p O)}
    (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C j J) {e : Fin n → O}
    {ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O}
    (hψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V e ψ) (i : Fin n) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.specialization J ψ (C.coord i) = τ (C.coord i) + τ (C.logCoordOrOne i) * e i := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.specialization_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.powerSeriesExtension_coord_eq C j J hG ψ hψ i, map_add, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.constantCoeff_teichmullerLift hj, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.constantCoeff_teichmullerLift hj,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.constantCoeff_teichmuller]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.val_specialization_sub_lt_one {τ : S →+* O} {j : S →+* WittVector p O} (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift C τ j)
    {J : S →+* MvPowerSeries (Fin n) (WittVector p O)}
    (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C j J) {e : Fin n → O}
    {ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O}
    (hψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V e ψ) (s : S) :
    V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.specialization J ψ s - τ s) < 1 := by
  have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.val_constantCoeff_sub_lt_one V hψ (J s)
  rw [hG.1 s, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.constantCoeff_teichmullerLift hj] at h
  exact h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.val_coord_pos {τ : S →+* O} (htp : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V C τ) (i : Fin n) (hi : i ∈ C.xs) :
    0 < V.v (τ (C.coord i)) :=
  pos_iff_ne_zero.2 fun h => htp.1 (Finset.prod_eq_zero (Finset.mem_univ i)
    (by rw [V.eq_zero _ h, zero_pow (by have := C.α_pos i hi; omega)]))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.val_nu_pos {τ : S →+* O} (htp : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V C τ) (i : Fin n) : 0 < V.v (τ (C.logCoordOrOne i)) := by
  by_cases hi : i ∈ C.xs
  · have hν : C.logCoordOrOne i = C.coord i := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne, hi]
    rw [hν]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.val_coord_pos V htp i hi
  · have hν : C.logCoordOrOne i = 1 := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne, hi]
    rw [hν, map_one, map_one]; exact zero_lt_one

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.isTiltPoint_specialization {τ : S →+* O} {j : S →+* WittVector p O} (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift C τ j)
    {J : S →+* MvPowerSeries (Fin n) (WittVector p O)}
    (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C j J) {e : Fin n → O}
    {ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O}
    (hψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V e ψ)
    (htp : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V C τ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V C (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.specialization J ψ) := by
  have hv : ∀ i, V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.specialization J ψ (C.coord i)) ^ C.α i = V.v (τ (C.coord i)) ^ C.α i := by
    intro i
    by_cases hi : i ∈ C.xs
    · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.specialization_coord V hj hG hψ i]
      have hν : C.logCoordOrOne i = C.coord i := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne, hi]
      rw [hν, show τ (C.coord i) + τ (C.coord i) * e i = τ (C.coord i) * (1 + e i) by ring, map_mul,
        Valuation.map_one_add_of_lt _ (hψ.1 i), mul_one]
    · rw [C.α_zero i hi, pow_zero, pow_zero]
  have hx : V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.specialization J ψ)) = V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C τ) := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer
    rw [map_prod, map_prod]
    exact Finset.prod_congr rfl fun i _ => by rw [map_pow, map_pow, hv i]
  exact ⟨fun h0 => htp.1 (V.eq_zero _ (by rw [← hx, h0, map_zero])), by rw [hx]; exact htp.2⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.specialization_mem_tiltPolydisc {τ : S →+* O} {j : S →+* WittVector p O} (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift C τ j)
    {J : S →+* MvPowerSeries (Fin n) (WittVector p O)}
    (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C j J) (htp : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V C τ) (ρ : Fin n → ℝ) (r : Fin n → O)
    (hr : ∀ i, (V.v (r i) : ℝ) = ρ i)
    (hρ : ∀ i, 0 < ρ i ∧ ρ i ≤ 1) (b : Fin n → O) (hb : ∀ i, V.v (b i) < 1)
    {ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O}
    (hψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V (fun i => r i * b i) ψ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MemTiltPolydisc (V := V) C τ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.specialization J ψ) ρ := by
  refine ⟨fun s => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.val_specialization_sub_lt_one V hj hG hψ s, fun i => ?_⟩
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.specialization_coord V hj hG hψ i, add_sub_cancel_left, map_mul, map_mul]
  have h2 : (V.v (b i) : ℝ) < 1 := by exact_mod_cast hb i
  have h3 : (0 : ℝ) < V.v (τ (C.logCoordOrOne i)) := by exact_mod_cast _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.val_nu_pos V htp i
  push_cast
  rw [hr i]
  have h4 := mul_pos (hρ i).1 h3
  nlinarith

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.exists_ballPoint_specialization_eq {τ : S →+* O} {j : S →+* WittVector p O} (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTeichmullerLift C τ j)
    {J : S →+* MvPowerSeries (Fin n) (WittVector p O)}
    (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C j J) (htp : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V C τ) (ρ : Fin n → ℝ) (r : Fin n → O)
    (hr : ∀ i, (V.v (r i) : ℝ) = ρ i)
    (hρ : ∀ i, 0 < ρ i ∧ ρ i ≤ 1) (τ' : S →+* O) (hτ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MemTiltPolydisc (V := V) C τ τ' ρ) :
    ∃ b : Fin n → O, (∀ i, V.v (b i) < 1) ∧
      ∀ ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O,
        _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V b ψ →
          _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.specialization J (ψ.comp (MvPowerSeries.rescaleAlgHom fun i => WittVector.teichmuller p (r i))) = τ' := by
  have hex : ∀ i, ∃ b, τ' (C.coord i) - τ (C.coord i) = (τ (C.logCoordOrOne i) * r i) * b ∧ V.v b < 1 := by
    intro i
    have h1 := hτ'.2 i
    have hpos : (0 : ℝ) < V.v (τ (C.logCoordOrOne i) * r i) := by
      rw [map_mul]; push_cast; rw [hr i]
      exact mul_pos (by exact_mod_cast _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.val_nu_pos V htp i) (hρ i).1
    have hlt : (V.v (τ' (C.coord i) - τ (C.coord i)) : ℝ) < V.v (τ (C.logCoordOrOne i) * r i) := by
      rw [map_mul]; push_cast; rw [hr i]; linarith
    obtain ⟨b, hb⟩ := V.dvd_of_le _ _ (show V.v (τ' (C.coord i) - τ (C.coord i)) ≤ V.v (τ (C.logCoordOrOne i) * r i) by
      exact_mod_cast hlt.le)
    refine ⟨b, hb, ?_⟩
    have h2 : (V.v (τ' (C.coord i) - τ (C.coord i)) : ℝ) = V.v (τ (C.logCoordOrOne i) * r i) * V.v b := by
      rw [hb, map_mul (V.v) (τ (C.logCoordOrOne i) * r i) b]; push_cast; ring
    by_contra hc
    push Not at hc
    have : (1 : ℝ) ≤ V.v b := by exact_mod_cast hc
    nlinarith
  choose b hb using hex
  refine ⟨b, fun i => (hb i).2, fun ψ hψ => ?_⟩
  have hψ' := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc.isOpenUnitBallPoint_rescale r b ψ hψ
  obtain ⟨j', hj', -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.exists_unique_teichmuller_lift n S C τ'
  have heq := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartMapEqOfCoordsEq_of_untiltNormIsValuation (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) C (p : WittVector p O)
    ((Ideal.Quotient.mk (Ideal.span {(p : WittVector p O)})).comp j')
    ((Ideal.Quotient.mk (Ideal.span {(p : WittVector p O)})).comp
      ((ψ.comp (MvPowerSeries.rescaleAlgHom fun i => WittVector.teichmuller p (r i))).toRingHom.comp J))
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.isDistinguished_p V) (fun i => ?_) (fun s => ?_)
  · ext s
    exact ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.constantCoeff_eq_of_mk_eq (RingHom.congr_fun heq s)).symm.trans (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.constantCoeff_teichmullerLift hj' s))
  · rw [RingHom.comp_apply, RingHom.comp_apply]
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.mk_eq_of_constantCoeff_eq
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.constantCoeff_teichmullerLift hj']
    show τ' (C.coord i) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.specialization J _ (C.coord i)
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.specialization_coord V hj hG hψ' i]
    linear_combination (hb i).1
  · rw [RingHom.comp_apply, RingHom.comp_apply, ← map_sub,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRingNorm.untiltRingNorm_mk (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.isDistinguished_p V), _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.untiltNorm_p_eq_val_constantCoeff, map_sub, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.constantCoeff_teichmullerLift hj']
    show V.v (τ' s - _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.specialization J _ s) < 1
    have h1 := hτ'.1 s
    have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.val_specialization_sub_lt_one V hj hG hψ' s
    calc V.v (τ' s - _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.specialization J _ s)
        = V.v ((τ' s - τ s) - (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.specialization J (ψ.comp (MvPowerSeries.rescaleAlgHom
            fun i => WittVector.teichmuller p (r i))) s - τ s)) := by ring_nf
      _ ≤ max (V.v (τ' s - τ s)) (V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.specialization J (ψ.comp (MvPowerSeries.rescaleAlgHom
            fun i => WittVector.teichmuller p (r i))) s - τ s)) :=
          Valuation.map_sub _ _ _
      _ < 1 := max_lt h1 h2
end

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BallPointSpecialization.SpecializationMap
