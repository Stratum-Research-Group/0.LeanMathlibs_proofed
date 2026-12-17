import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.IsCoordinateEmbedding.CoordinateEmbeddings
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallRadiusBound
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartDistFunctoriality
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.ExtensionAlongCharts
open NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.sameCentre_of_isBallPoint (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {m : ℕ} {S'' : Type u} [CommRing S''] (C'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart m S'')
    (je : S'' →+* WittVector p O) (J : S'' →+* MvPowerSeries (Fin m) (WittVector p O))
    (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C'' je J) {ε : Fin m → O}
    (ψ : MvPowerSeries (Fin m) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (hψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint Vp ε ψ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp je (ψ.toRingHom.comp J) := by
  intro s
  obtain ⟨c, hc, hci⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.BallRadius.exists_valuation_eq_ballRadius Vp ε
  have hc1 : Vp.v c < 1 := hc ▸ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.ballRadius_lt_one Vp hψ.1
  set f : MvPowerSeries (Fin m) (WittVector p O) :=
    J s - MvPowerSeries.C (MvPowerSeries.constantCoeff (J s)) with hf
  have hf0 : MvPowerSeries.constantCoeff f = 0 := by simp [hf]
  have hmem := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.BallRadius.mem_span_of_isOpenUnitBallPoint Vp f hf0 ε ψ hψ c hci
  have heq : (ψ.toRingHom.comp J) s - je s = ψ f := by
    rw [hf, map_sub, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UnitBallSurjectivity.map_C, hG.1 s]; rfl
  rw [heq]
  obtain ⟨x, hx⟩ := Ideal.mem_span_singleton'.1 hmem
  rw [← hx, map_mul]
  have h1 : WittVector.constantCoeff (WittVector.teichmuller p c) = c := by
    simp [WittVector.constantCoeff, WittVector.teichmuller_coeff_zero]
  rw [h1, map_mul]
  calc Vp.v (WittVector.constantCoeff x) * Vp.v c ≤ 1 * Vp.v c :=
        mul_le_mul_of_nonneg_right (Vp.le_one _) zero_le'
    _ = Vp.v c := one_mul _
    _ < 1 := hc1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.radius_extendAlong_le (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n m : ℕ} (e : Fin n → Fin m) (he : Function.Injective e) (ε : Fin n → O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.extendAlong e ε 0) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius Vp ε := by
  refine Finset.sup_le fun k _ => ?_
  by_cases hk : ∃ i, e i = k
  · obtain ⟨i, rfl⟩ := hk
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.extendAlong_apply e he]
    exact Finset.le_sup (f := fun i => Vp.v (ε i)) (Finset.mem_univ i)
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.extendAlong_of_not_mem_range e ε 0 k hk, map_zero]
    exact zero_le'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.valuation_extendAlong_lt_one (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n m : ℕ} (e : Fin n → Fin m) (he : Function.Injective e) {ε : Fin n → O}
    (hε : ∀ i, Vp.v (ε i) < 1) (k : Fin m) : Vp.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.extendAlong e ε 0 k) < 1 := by
  by_cases hk : ∃ i, e i = k
  · obtain ⟨i, rfl⟩ := hk
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.extendAlong_apply e he]
    exact hε i
  · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.extendAlong_of_not_mem_range e ε 0 k hk, map_zero]
    exact zero_lt_one

variable {n n' m : ℕ} {S S' S'' : Type u} [CommRing S] [CommRing S'] [CommRing S'']
  {C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S} {C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n' S'} {Φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C C'} {C'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart m S''} {Ψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p C' C''}
  {e : Fin n → Fin m}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.isLift_extendAlong (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.IsCoordinateEmbedding C C' Φ C'' Ψ e) (je : S'' →+* WittVector p O)
    {τ : Fin n → O}
    (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp C ((je.comp Ψ.Φ).comp Φ.Φ) τ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp C'' je (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.extendAlong e τ 1) := by
  refine ⟨fun k hk => ?_, ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := h.xIndices_subset_range k hk
    obtain ⟨w, hw, hx⟩ := hL.1 i ((h.mem_xIndices_iff i).1 hk)
    refine ⟨w, hw, ?_⟩
    rw [h.coordinate_eq, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.extendAlong_apply e h.inj]
    exact hx
  · rw [h.prod_eq (fun i => τ i ^ C.α i) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.extendAlong e τ 1) fun i => by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.extendAlong_apply e h.inj, h.exponent_eq]]
    exact hL.2.1
  · rw [h.prod_eq (fun i => τ i ^ C.α i) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.extendAlong e τ 1) fun i => by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.extendAlong_apply e h.inj, h.exponent_eq]]
    exact hL.2.2

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartSurjectivity.ExtensionAlongCharts
