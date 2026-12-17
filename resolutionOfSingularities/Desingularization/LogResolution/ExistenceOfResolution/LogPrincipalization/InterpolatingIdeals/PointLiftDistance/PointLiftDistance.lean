import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.RadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartDistFunctoriality
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianBallPoint
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormEstimates
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.PointLiftDistance.PointLiftDistance
section
open MvPowerSeries NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.PointLiftDistance.untiltNorm_unit_mul (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {u : WittVector p O} (hu : IsUnit u) (ξ x : WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (u * ξ) x = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm
  congr 2
  ext c
  simp only [Set.mem_ofPred_eq]
  have : Ideal.span ({WittVector.teichmuller p c, u * ξ} : Set (WittVector p O)) =
      Ideal.span ({WittVector.teichmuller p c, ξ} : Set (WittVector p O)) := by
    rw [Ideal.span_insert, Ideal.span_insert, Ideal.span_singleton_mul_left_unit hu]
  rw [this]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.PointLiftDistance.isNear_comp_of_isOpenUnitBallPoint (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S)
    (j : S →+* WittVector p O)
    (J : S →+* MvPowerSeries (Fin n) (WittVector p O)) (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C j J) (ε : Fin n → O)
    (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (hψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V ε ψ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V j (ψ.toRingHom.comp J) := by
  intro s
  obtain ⟨c, hc, hci⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.BallRadius.exists_valuation_eq_ballRadius V ε
  have hc1 : V.v c < 1 := by
    rw [hc]
    rcases isEmpty_or_nonempty (Fin n) with h | h
    · simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius, Finset.univ_eq_empty]
    · exact (Finset.sup_lt_iff (by simp)).2 fun i _ => hψ.1 i
  have hf : MvPowerSeries.constantCoeff (J s - MvPowerSeries.C (j s)) = 0 := by
    simp [hJ.1 s]
  have hm := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.BallRadius.mem_span_of_isOpenUnitBallPoint V _ hf ε ψ hψ c hci
  have e : (ψ.toRingHom.comp J) s - j s = ψ (J s - MvPowerSeries.C (j s)) := by
    rw [map_sub, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation.map_C]; rfl
  rw [e]
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 hm
  rw [← hy, map_mul, WittVector.constantCoeff_apply, WittVector.constantCoeff_apply,
    WittVector.teichmuller_coeff_zero, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (V.le_one _)) hc1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.PointLiftDistance.exists_isLift_isNear_of_chartDistance_lt_sq (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) {n : ℕ} {S S' : Type u} [CommRing S] [CommRing S']
    (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C') (j' : S' →+* WittVector p O) (τ' : Fin n → O)
    (J' : S' →+* MvPowerSeries (Fin n) (WittVector p O))
    (E : Fin n → MvPowerSeries (Fin n) (WittVector p O))
    (hl' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C' j' τ') (hJ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C' j' J') (hE0 : ∀ i, constantCoeff (E i) = 0)
    (hE : ∀ i, J' (L.Φ (C.coord i)) = algebraMap (WittVector p O) _ (j' (L.Φ (C.coord i))) +
      algebraMap (WittVector p O) _ (j' (L.Φ (C.logCoordOrOne i))) * E i)
    (jQ : S →+* WittVector p O) (τQ : Fin n → O) (hlQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C jQ τQ)
    (hSC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V (j'.comp L.Φ) jQ)
    (hd : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C (j'.comp L.Φ) jQ < _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.jacobianDet E) ^ 2) :
    ∃ (jQ' : S' →+* WittVector p O) (τQ' : Fin n → O), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C' jQ' τQ' ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter V j' jQ' ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C' j' jQ' * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.jacobianDet E) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C (j'.comp L.Φ) jQ ∧
      Ideal.span {jQ' (C'.equation p)} = Ideal.span {jQ (C.equation p)} ∧
      ∀ s, jQ' (L.Φ s) - jQ s ∈ Ideal.span {jQ (C.equation p)} := by
  set j := j'.comp L.Φ with hj
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  have hm1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.jacobianDet E) ≤ 1 :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation.untiltNorm_le_one hN (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished V n S' C' j' τ' hl') _
  have hd1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C j jQ < 1 := lt_of_lt_of_le hd (pow_le_one₀ zero_le hm1)
  obtain ⟨J, hJ⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsUniquePowerSeriesExtension (p := p) (O := O) n S C j).1
  obtain ⟨⟨τ, hτ, -⟩, E₂, hE₂0, hE₂, hsub⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.logLiftFunctoriality V n S n S' C C' L j' τ' J' J hl' hJ' hJ
  obtain ⟨D, hD⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.jacDetIsIntrinsic V n S S' C C' L
  have hdet : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.jacobianDet E₂ = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.jacobianDet E := by
    rw [hD j' τ' J' E₂ hl' hJ' hE₂0 hE₂, hD j' τ' J' E hl' hJ' hE0 hE]
  obtain ⟨h, hh⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationEqDistinguishedPowerSeries V n S C j τ J hτ hJ
  obtain ⟨h', hh'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationEqDistinguishedPowerSeries V n S' C' j' τ' J' hl' hJ'
  obtain ⟨ε, ψ, hψ, hspan, hcong⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsBallPointOfChartDistLtOne V n S hAC C j jQ τ τQ J hτ hlQ hJ hSC hd1
  obtain ⟨hlψ, hdψ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.ballPointIsLiftAndChartDistEqRadius V n S C j τ J ε ψ hτ hJ hψ
  have hdi := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.chartDistIndepOfLift V n S hAC C j j jQ (ψ.toRingHom.comp J) τ τ τQ τ hτ hτ hlQ hlψ
    (fun s => by simp) (fun s => by rw [← neg_sub]; exact (Ideal.neg_mem_iff _).2 (hcong s)) hSC hd1
  have hrad : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V ε = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C j jQ := hdψ.symm.trans hdi
  have hc0 : constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries (∏ i, τ i ^ C.α i) h) = j' L.v * j' (C'.equation p) := by
    rw [← hh, hJ.1, hj, RingHom.comp_apply, L.map_relation, map_mul]
  have hmE : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries (∏ i, τ i ^ C.α i) h)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.jacobianDet E₂) =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.jacobianDet E) := by
    rw [hc0, hdet, _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.PointLiftDistance.untiltNorm_unit_mul V (L.v_unit.map j')]
  have hsubst : subst E₂ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries (∏ i, τ i ^ C.α i) h) = J' L.v * _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries (∏ l, τ' l ^ C'.α l) h' := by
    rw [← hh, hsub, L.map_relation, map_mul, hh']
  obtain ⟨ε', ψ', hψ', hrad', hspan', hcong'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsBallPointOfDistLtJacobianSq V n hAC _ _ h h' (J' L.v) E₂ hτ.2.2
    hl'.2.2 hE₂0 (L.v_unit.map J') hsubst ε ψ hψ (by rw [hmE, hrad]; exact hd)
  obtain ⟨hlQ', hdQ'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.ballPointIsLiftAndChartDistEqRadius V n S' C' j' τ' J' ε' ψ' hl' hJ' hψ'
  have hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (jQ (C.equation p)) := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished V n S C jQ τQ hlQ
  have hsp : Ideal.span {ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries (∏ i, τ i ^ C.α i) h)} = Ideal.span {jQ (C.equation p)} := by
    rw [← hh]; exact hspan
  refine ⟨ψ'.toRingHom.comp J', τ', hlQ', _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.PointLiftDistance.isNear_comp_of_isOpenUnitBallPoint V C' j' J' hJ' ε' ψ' hψ', ?_, ?_, ?_⟩
  · rw [hdQ', ← hmE, ← hrad]; exact hrad'
  · rw [← hsp, ← hspan', ← hh']; rfl
  · intro s
    have ha : HasSubst E₂ := hasSubst_of_constantCoeff_zero hE₂0
    have hrad1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V ε < 1 := hrad ▸ hd1
    have hX : ∀ i, (ψ'.comp (substAlgHom (R := WittVector p O) ha)) (X i) = ψ' (E₂ i) := by
      intro i; rw [AlgHom.comp_apply, substAlgHom_X]
    have hle : ∀ i, V.v (ε i) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V ε := fun i =>
      Finset.le_sup (f := fun i => V.v (ε i)) (Finset.mem_univ i)
    have hc' : ∀ i, ψ' (E₂ i) - WittVector.teichmuller p (ε i) ∈ Ideal.span {jQ (C.equation p)} :=
      fun i => hsp ▸ hcong' i
    have key := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation.sub_mem_span_of_sub_X_mem_span hN hξ (ψ'.comp (substAlgHom (R := WittVector p O) ha)) ψ hrad1
      (fun i => by rw [hX, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation.untiltNorm_eq_of_sub_mem_span hN hξ (hc' i), _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation.untiltNorm_teichmuller hN hξ]; exact hle i)
      (fun i => by rw [hψ.2, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.NewtonApproximation.untiltNorm_teichmuller hN hξ]; exact hle i)
      (fun i => by rw [hX, hψ.2]; exact hc' i) (J s)
    have e1 : (ψ'.toRingHom.comp J') (L.Φ s) =
        (ψ'.comp (substAlgHom (R := WittVector p O) ha)) (J s) := by
      rw [AlgHom.comp_apply, substAlgHom_apply, hsub s]; rfl
    rw [e1]
    have := Ideal.sub_mem _ key (hcong s)
    convert this using 1
    ring

end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.PointLiftDistance.PointLiftDistance
