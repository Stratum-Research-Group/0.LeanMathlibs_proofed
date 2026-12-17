import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.SeminormOfCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LiftMonomialNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.AmbientToricChart
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogCoordinateSeminorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}

theorem seminorm_logCoord_eq_of_chartDistance_lt_one (hCy : UntiltFieldIsValued V) {π : IdealSheaf k K} {U : PointSpace k K} {c : ZariskiChart p π U} {P Q : UntiltPoint V k K' t}
    {j j' : c.S →+* WittVector p O} {τ τ' : Fin c.n → O}
    (hP : IsChartLift c (IsScalarTower.toAlgHom k K K') P j τ) (hQ : IsChartLift c (IsScalarTower.toAlgHom k K K') Q j' τ')
    (hd : (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V c.C j j' : ℝ) < 1) {i : Fin c.n} (hi : i ∈ c.C.xs) :
    Q.seminorm (algebraMap K K' ((c.xA i : c.A) : K)) = P.seminorm (algebraMap K K' ((c.xA i : c.A) : K)) := by
  have eP := UntiltChartLift.seminorm_eq_untiltNorm_lift hCy hP (c.xA i) (c.C.coord i) (c.hx i).symm
  have eQ := UntiltChartLift.seminorm_eq_untiltNorm_lift hCy hQ (c.xA i) (c.C.coord i) (c.hx i).symm
  simp only [IsScalarTower.coe_toAlgHom'] at eP eQ
  rw [eP, eQ, UntiltChartLift.untiltNorm_lift_coord V hP.2.1 P.dist i hi]
  have hspan := UntiltChartLift.span_lift_definingEquation_eq_span_untiltGenerator hCy hQ
  have hd' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V c.C j j' < 1 := by exact_mod_cast hd
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance at hd'
  have hi' := (Finset.sup_lt_iff (by simp)).1 hd' i (Finset.mem_univ i)
  simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.logFactor, if_pos hi] at hi'
  rw [UntiltChartLift.untiltNorm_congr_of_span_eq V hspan, UntiltChartLift.untiltNorm_congr_of_span_eq V hspan, UntiltChartLift.untiltNorm_lift_coord V hP.2.1 Q.dist i hi] at hi'
  have hpos : 0 < V.v (τ i) := pos_iff_ne_zero.2 (UntiltChartLift.v_ne_zero_of_isLift V hP.2.1 i hi)
  have hlt : untiltNorm V Q.ξ (j' (c.C.coord i) - j (c.C.coord i)) < untiltNorm V Q.ξ (j (c.C.coord i)) := by
    rw [UntiltChartLift.untiltNorm_lift_coord V hP.2.1 Q.dist i hi]
    exact (div_lt_one hpos).1 hi'
  have key := UntiltChartLift.untiltNorm_add_eq_of_lt V Q.dist hlt
  rw [sub_add_cancel, UntiltChartLift.untiltNorm_lift_coord V hP.2.1 Q.dist i hi] at key
  exact_mod_cast key

theorem seminorm_eq_v_of_isTiltAt (hCy : UntiltFieldIsValued V) {P : UntiltPoint V k K' t} {x : K'} {c : O} (h : IsTiltAt P x c) : P.seminorm x = V.v c := by
  obtain ⟨hx, he⟩ := h
  obtain ⟨h1, -, -, -, -, h6, -⟩ := hCy P.ξ P.dist
  unfold UntiltPoint.seminorm
  rw [dif_pos hx, he, h6, h1, (ChartDistanceProperties.untiltNormIsValuation V P.ξ P.dist).1 c]
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogCoordinateSeminorm
