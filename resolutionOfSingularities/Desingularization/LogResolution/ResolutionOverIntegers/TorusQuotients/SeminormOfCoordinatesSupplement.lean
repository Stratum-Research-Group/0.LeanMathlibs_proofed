import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.UntiltNormOfLift
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.SeminormOfCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.SeminormOfCoordinatesSupplement
open scoped BigOperators
section
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} [Algebra k (WittVector p O)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSeminorm.seminorm_coord_eq_of_chartDist_lt_one (hCy : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V) {π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K} {U : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K} {c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U} {P Q : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K'}
    {j j' : c.S →+* WittVector p O} {τ τ' : Fin c.n → O}
    (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsChartLift c (IsScalarTower.toAlgHom k K K') P j τ) (hQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsChartLift c (IsScalarTower.toAlgHom k K K') Q j' τ')
    (hd : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V c.C j j' : ℝ) < 1) {i : Fin c.n} (hi : i ∈ c.C.xs) :
    Q.seminorm (algebraMap K K' ((c.σ (c.C.coord i) : c.A) : K)) = P.seminorm (algebraMap K K' ((c.σ (c.C.coord i) : c.A) : K)) := by
  have eP := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.seminorm_eq_untiltNorm_lift hCy hP (c.C.coord i)
  have eQ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.seminorm_eq_untiltNorm_lift hCy hQ (c.C.coord i)
  simp only [IsScalarTower.coe_toAlgHom'] at eP eQ
  rw [eP, eQ, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.untiltNorm_lift_coord V hP.2.1 P.dist i hi]
  have hspan := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.span_lift_definingEquation_eq_span_untiltGenerator hCy hQ
  have hd' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V c.C j j' < 1 := by exact_mod_cast hd
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist at hd'
  have hi' := (Finset.sup_lt_iff (by simp)).1 hd' i (Finset.mem_univ i)
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne, if_pos hi] at hi'
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.untiltNorm_congr_of_span_eq V hspan, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.untiltNorm_congr_of_span_eq V hspan, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.untiltNorm_lift_coord V hP.2.1 Q.dist i hi] at hi'
  have hpos : 0 < V.v (τ i) := pos_iff_ne_zero.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.v_ne_zero_of_isPointLift V hP.2.1 i hi)
  have hlt : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V Q.ξ (j' (c.C.coord i) - j (c.C.coord i)) < _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V Q.ξ (j (c.C.coord i)) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.untiltNorm_lift_coord V hP.2.1 Q.dist i hi]
    exact (div_lt_one hpos).1 hi'
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.untiltNorm_add_eq_of_lt V Q.dist hlt
  rw [sub_add_cancel, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.untiltNorm_lift_coord V hP.2.1 Q.dist i hi] at this
  exact_mod_cast this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSeminorm.seminorm_eq_of_isTiltOfValue (hCy : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V) {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K'} {x : K'} {c : O} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsTiltOfValue P x c) : P.seminorm x = V.v c := by
  obtain ⟨hx, he⟩ := h
  obtain ⟨h1, -, -, -, -, h6, -⟩ := hCy P.ξ P.dist
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint.seminorm
  rw [dif_pos hx, he, h6, h1, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V P.ξ P.dist).1 c]
end

end

end Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.SeminormOfCoordinatesSupplement
