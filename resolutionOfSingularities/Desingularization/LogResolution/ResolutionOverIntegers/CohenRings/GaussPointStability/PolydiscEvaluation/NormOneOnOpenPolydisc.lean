import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.GradedResidueFunction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.CoordinateNorms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LiftMonomialNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
open scoped BigOperators
open NNReal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm
universe u

namespace TorusPointEvaluation
section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O}
variable {F₀ : EquivariantBoundaryVariety k K 0} {N l : ℕ} {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K'} {m : ℕ} {t : Fin m → k}
  {P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' t}

theorem constantCoeffAlgHom_distinguishedPowerSeries_eq (S : PolydiscData V F₀ N X' P) : (WittResidue.constantCoeffAlgHom S.c.n) (distinguishedPowerSeries S.tiltUniformizer S.h) = S.j (S.c.C.definingEquation p) := by
  show MvPowerSeries.constantCoeff (distinguishedPowerSeries S.tiltUniformizer S.h) = _
  rw [PolydiscData.tiltUniformizer, ← S.phi, S.isFormalExpansionMap.1]

theorem isDistinguished_constantCoeffAlgHom_distinguishedPowerSeries (S : PolydiscData V F₀ N X' P) : IsDistinguished V ((WittResidue.constantCoeffAlgHom S.c.n) (distinguishedPowerSeries S.tiltUniformizer S.h)) := by
  rw [constantCoeffAlgHom_distinguishedPowerSeries_eq]; exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished V S.c.n S.c.S S.c.C S.j S.τ S.lift.2.1

theorem constantCoeffAlgHom_mem_span_untiltGenerator (hC : UntiltFieldIsValued V) (S : PolydiscData V F₀ N X' P) : (WittResidue.constantCoeffAlgHom S.c.n) (distinguishedPowerSeries S.tiltUniformizer S.h) ∈ Ideal.span {P.ξ} := by
  rw [constantCoeffAlgHom_distinguishedPowerSeries_eq, ← UntiltChartLift.span_lift_definingEquation_eq_span_untiltGenerator hC S.lift]; exact Ideal.mem_span_singleton_self _

theorem laurentSubalgebra_le_support (hC : UntiltFieldIsValued V) (S : PolydiscData V F₀ N X' P) : laurentSubalgebra (k := k) S.c X'.v ≤ P.R := by
  have hN := ChartDistanceProperties.untiltNormIsValuation V
  rw [laurentSubalgebra, Algebra.adjoin_le_iff]
  rintro x (((⟨a, rfl⟩ | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · exact (S.lift.2.2 a (LaurentExpansion.liftFromChartRing S.c a) (LaurentExpansion.mk_liftFromChartRing S.c a)).1
  · obtain ⟨h, hn⟩ := LaurentExpansion.exists_untiltFieldNorm_eval_boundaryMonomial hC hN S
    exact LaurentExpansion.inv_mem_support_of_untiltFieldNorm_ne_zero hC h (by rw [hn]; exact fun h0 => LaurentExpansion.tiltUniformizer_ne_zero S (V.eq_zero _ h0))
  · exact (S.tilt i).1
  · obtain ⟨h, hn⟩ := LaurentExpansion.exists_untiltFieldNorm_eval_var hC hN S i
    exact LaurentExpansion.inv_mem_support_of_untiltFieldNorm_ne_zero hC h (by rw [hn]; exact LaurentExpansion.v_varTilt_ne_zero hC hN S i)

theorem isEvalAt_centerTorusPoint (hC : UntiltFieldIsValued V) (S : PolydiscData V F₀ N X' P) :
    IsEvalAt V S.c S.J S.vb X'.v (WittResidue.centerTorusPoint S.c.n 1) P.ξ
      (P.η.comp (Subalgebra.inclusion (laurentSubalgebra_le_support hC S)).toRingHom) := by
  refine ⟨fun a s hs hL => ?_, fun i hi => ?_⟩
  · obtain ⟨h, he⟩ := S.lift.2.2 a s hs
    refine (Eq.trans (b := P.η ⟨_, h⟩) rfl he.symm).trans ?_
    show _ = algebraMap _ _ (Ideal.Quotient.mk _ (MvPowerSeries.constantCoeff (S.J s)))
    rw [S.isFormalExpansionMap.1]
  · obtain ⟨h, he⟩ := S.tilt i
    refine (Eq.trans (b := P.η ⟨_, h⟩) rfl he).trans ?_
    simp [WittResidue.centerTorusPoint]

theorem wittResidue_evalLaurent_ne_zero (hC : UntiltFieldIsValued V) (S : PolydiscData V F₀ N X' P) {E : K' → LaurentPowerSeries p O S.c.n l} (hE : IsLaurentRepresentation S E)
    (hRaL : S.chartRing ≤ laurentSubalgebra (k := k) S.c X'.v) :
    WittResidue.wittResidue V (evalLaurent (E S.f) (WittResidue.centerTorusPoint S.c.n 1)) ≠ 0 := by
  rw [← WittResidue.untiltNorm_eq_one_iff V P.dist]
  have h1 := hE S.f S.fT (hRaL S.fT) (WittResidue.centerTorusPoint S.c.n 1) (WittResidue.isOpenUnitBallPoint_constantCoeffAlgHom V _) P.ξ P.dist (constantCoeffAlgHom_mem_span_untiltGenerator hC S) _
    (isEvalAt_centerTorusPoint hC S)
  have hfP : S.f ∈ P.R := laurentSubalgebra_le_support hC S (hRaL S.fT)
  have h2 := S.fP
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint.seminorm at h2
  rw [dif_pos hfP] at h2
  have h3 : untiltFieldNorm V P.ξ (P.η ⟨S.f, hfP⟩) = 1 := by exact_mod_cast h2
  have h4 : P.η ⟨S.f, hfP⟩ = _ := h1
  rw [h4, LaurentExpansion.untiltFieldNorm_algebraMap_mk hC P.dist] at h3
  exact h3

end
end TorusPointEvaluation

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.TorusPointEvaluation in
theorem normEqOneOnOpenPolydisc {k : Type u} [CommRing k] [IsLocalRing k] (hEv : ExistsEvalAtPolydiscPoint k) (hR : ChartRingLeLaurentSubalgebra k) (hL : ExistsLaurentRepresentation k) : NormEqOneOnOpenPolydisc k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red e₀ mt s₀ t₀ φ₀ hFrobeniusLiftBase hac hCy F₀ N l X' hb P hP S q hq ξ hξ hmem e he hf
  classical
  obtain ⟨E, hE⟩ := hL K K' p O V κ red e₀ mt s₀ t₀ φ₀ hFrobeniusLiftBase hac hCy F₀ N l X' hb P hP S
  have hRaL := hR K K' p O V κ red e₀ mt s₀ t₀ φ₀ hFrobeniusLiftBase hac hCy F₀ N l X' hb P hP S
  have hEvS := hEv K K' p O V κ red e₀ mt s₀ t₀ φ₀ hFrobeniusLiftBase hac hCy F₀ N l X' hb P hP S
  obtain ⟨dd, hdd⟩ := S.fhom
  have h1 := hE S.f S.fT hf q hq ξ hξ hmem e he
  rw [h1, LaurentExpansion.untiltFieldNorm_algebraMap_mk hCy hξ, WittResidue.untiltNorm_eq_one_iff V hξ, WittResidue.wittResidue_evalLaurent_eq_residueFunction V E S.f q hq,
    WittResidue.residueFunction_eq_mul_unitMonomial_of_mem_piece S hE hRaL hEvS (isDistinguished_constantCoeffAlgHom_distinguishedPowerSeries S) dd S.fT hdd]
  refine mul_ne_zero ?_ (Units.ne_zero _)
  have h0 := wittResidue_evalLaurent_ne_zero hCy S hE hRaL
  rw [WittResidue.wittResidue_evalLaurent_eq_residueFunction V E S.f _ (WittResidue.isOpenUnitBallPoint_constantCoeffAlgHom V _)] at h0
  simpa [WittResidue.centerTorusPoint, WittResidue.residueUnits_one] using h0

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation
