import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.UntiltNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.FunctionNormsUnderMoves
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.UntiltNormBounds
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.CoordinateMoves
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.untiltNorm_sub_le (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p)
    (j j' : χ.S →+* WittVector p O) (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j) (hP' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j') (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp j j')
    (hdlt : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ.C j j' < 1) (s : χ.S) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j' (χ.C.equation p)) (j' s - j s) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ.C j j' := by
  obtain ⟨⟨τ, hL⟩, hD⟩ := hP
  obtain ⟨⟨τ', hL'⟩, hD'⟩ := hP'
  obtain ⟨J, hJ⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsUniquePowerSeriesExtension (p := p) (O := O) χ.n χ.S χ.C j).1
  obtain ⟨ε, ψ, hε, -, hcong⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.existsBallPointOfChartDistLtOne Vp χ.n χ.S hAC χ.C j j' τ τ' J hL hL' hJ hS hdlt
  obtain ⟨hLk, hdk⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.ballPointIsLiftAndChartDistEqRadius Vp χ.n χ.S χ.C j τ J ε ψ hL hJ hε
  have hdeq := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.chartDistIndepOfLift Vp χ.n χ.S hAC χ.C j j j' (ψ.toRingHom.comp J) τ τ τ' τ hL hL hL' hLk
    (fun s => by simp) (fun s => by rw [← neg_sub]; exact neg_mem (hcong s)) hS hdlt
  have hrad : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius Vp ε = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ.C j j' := hdk.symm.trans hdeq
  have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j' (χ.C.equation p)) (j' s - j s) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j' (χ.C.equation p)) (ψ (J s - algebraMap (WittVector p O) _ (j s))) := by
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.untiltNorm_congr Vp hD'
    rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
    have : j' s - j s - (ψ (J s) - j s) = j' s - ψ (J s) := by ring
    rw [this]; exact hcong s
  rw [h1, ← hrad]
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.normLeRadiusOfConstantCoeffZero Vp χ.n _ ε ψ _ _ hε hD'
  rw [map_sub, hJ.1 s]
  simp [MvPowerSeries.algebraMap_apply]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.coords_move (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (j j' : S →+* WittVector p O)
    {τ τ' : Fin n → O} (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp C j τ) (hL' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp C j' τ') (hD' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp (j' (C.equation p)))
    (hdlt : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp C j j' < 1) {i : Fin n} (hi : i ∈ C.xs) :
    Vp.v (τ' i) = Vp.v (τ i) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j' (C.equation p)) (j' (C.coord i) - j (C.coord i)) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp C j j' * Vp.v (τ i) := by
  obtain ⟨w, hw, hjt⟩ := hL.1 i hi
  obtain ⟨w', hw', hjt'⟩ := hL'.1 i hi
  have hpos : 0 < Vp.v (τ i) :=
    pos_iff_ne_zero.mpr (fun h => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.lift_coordinate_ne_zero Vp hL hi (Vp.eq_zero _ h))
  have hle : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j' (C.equation p)) (j' (C.coord i) - j (C.coord i)) / _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j' (C.equation p)) (j (C.logCoordOrOne i)) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp C j j' :=
    Finset.le_sup (f := fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j' (C.equation p)) (j' (C.coord i) - j (C.coord i)) /
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j' (C.equation p)) (j (C.logCoordOrOne i))) (Finset.mem_univ i)
  have hν : C.logCoordOrOne i = C.coord i := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne, hi]
  rw [hν, hjt, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.untiltNorm_teichmuller_mul_unit Vp hD' _ hw] at hle
  refine ⟨?_, ?_⟩
  · have h5 := (div_lt_one hpos).mp (lt_of_le_of_lt hle hdlt)
    have hlt3 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j' (C.equation p)) (j' (C.coord i) - WittVector.teichmuller p (τ i) * w) <
        _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j' (C.equation p)) (WittVector.teichmuller p (τ i) * w) := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.untiltNorm_teichmuller_mul_unit Vp hD' _ hw]; exact h5
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.untiltNorm_eq_of_sub_lt Vp hD' hlt3
    rwa [hjt', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.untiltNorm_teichmuller_mul_unit Vp hD' _ hw', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.untiltNorm_teichmuller_mul_unit Vp hD' _ hw] at this
  · rw [hjt]; exact (div_le_iff₀ hpos).mp hle

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.exists_displacement (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p)
    (j j' : χ.S →+* WittVector p O) (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j) (hP' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j') (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasSameCenter Vp j j')
    (hdlt : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ.C j j' < 1) : ∃ η : Fin χ.n → WittVector p O,
      (∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j' (χ.C.equation p)) (η i) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ.C j j') ∧
      ∀ i, j (χ.C.coord i) = j' (χ.C.coord i) + j' (χ.C.logCoordOrOne i) * η i := by
  have key : ∀ i, ∃ e, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j' (χ.C.equation p)) e ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ.C j j' ∧
      j (χ.C.coord i) = j' (χ.C.coord i) + j' (χ.C.logCoordOrOne i) * e := by
    intro i
    obtain ⟨⟨τ, hL⟩, hD⟩ := hP
    obtain ⟨⟨τ', hL'⟩, hD'⟩ := hP'
    by_cases hi : i ∈ χ.C.xs
    · obtain ⟨hv, hb⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.coords_move Vp χ.C j j' hL hL' hD' hdlt hi
      obtain ⟨w, hw, hjt⟩ := hL.1 i hi
      obtain ⟨w', hw', hjt'⟩ := hL'.1 i hi
      obtain ⟨u, hu⟩ := Vp.dvd_of_le (τ i) (τ' i) hv.ge
      have hν : χ.C.logCoordOrOne i = χ.C.coord i := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne, hi]
      have h1 : w' * ↑hw'.unit⁻¹ = 1 := hw'.mul_val_inv
      have heq : j (χ.C.coord i) = j' (χ.C.coord i) + j' (χ.C.logCoordOrOne i) * ((WittVector.teichmuller p u * w - w') * ↑hw'.unit⁻¹) := by
        rw [hν, hjt', hjt, hu, map_mul]
        linear_combination (-(WittVector.teichmuller p (τ' i)) * (WittVector.teichmuller p u * w - w')) * h1
      refine ⟨_, ?_, heq⟩
      have hpos : 0 < Vp.v (τ i) :=
        pos_iff_ne_zero.mpr (fun h => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.lift_coordinate_ne_zero Vp hL hi (Vp.eq_zero _ h))
      have h2 : j' (χ.C.coord i) - j (χ.C.coord i) = -(j' (χ.C.logCoordOrOne i) * ((WittVector.teichmuller p u * w - w') * ↑hw'.unit⁻¹)) := by
        rw [heq]; ring
      rw [h2, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.untiltNorm_neg Vp hD', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.untiltNorm_mul Vp hD', hν, hjt', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.untiltNorm_teichmuller_mul_unit Vp hD' _ hw', hv] at hb
      rw [mul_comm (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist Vp χ.C j j')] at hb
      exact le_of_mul_le_mul_left hb hpos
    · have hν : χ.C.logCoordOrOne i = 1 := by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne, hi]
      refine ⟨j (χ.C.coord i) - j' (χ.C.coord i), ?_, by rw [hν, map_one]; ring⟩
      rw [← neg_sub, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MovingUntiltPoints.untiltNorm_neg Vp hD']
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.untiltNorm_sub_le Vp hAC χ j j' ⟨⟨τ, hL⟩, hD⟩ ⟨⟨τ', hL'⟩, hD'⟩ hS hdlt _
  choose η hη using key
  exact ⟨η, fun i => (hη i).1, fun i => (hη i).2⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.linearPart_fibreFunction_mem (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (j : S →+* WittVector p O)
    {τ : Fin n → O} (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift Vp C j τ) (J : S →+* MvPowerSeries (Fin n) (WittVector p O)) (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPowerSeriesExtension C j J)
    (k : Fin n) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff J (C.equation p) k ∈ Ideal.span {WittVector.teichmuller p (∏ i, τ i ^ C.α i)} := by
  obtain ⟨h, hh⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationEqDistinguishedPowerSeries Vp n S C j τ J hL hJ
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.linearJetCoeff
  rw [hh, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries, map_sub, MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, RingHom.id_apply, MvPowerSeries.coeff_C, if_neg (by simp), MvPowerSeries.coeff_C_mul, zero_sub]
  exact Ideal.mem_span_singleton.mpr ⟨-(MvPowerSeries.coeff (Finsupp.single k 1) h), by ring⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetBoundsUnderPointChange.CoordinateMoves
