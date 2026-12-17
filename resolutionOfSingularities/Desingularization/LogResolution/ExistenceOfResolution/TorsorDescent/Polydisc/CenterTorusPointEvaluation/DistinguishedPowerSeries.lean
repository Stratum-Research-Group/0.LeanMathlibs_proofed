import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.SeminormOfChartLift
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentGaussNorm.PolydiscPointsAndLaurentSeries
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.BoundaryMonomials
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.UnitFactors
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.UntiltFieldNorm
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.ResidueFunctionOnPieces
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.ResidueUnitLift
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ClosedPolydisc
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ClosedPolydiscSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.WittVectorResidueSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.CenterTorusPointEvaluation.DistinguishedPowerSeries
open scoped BigOperators
open NNReal
section
universe u

section
section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} [Algebra k (WittVector p O)]
variable {F₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K 0} {N l : ℕ} {X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K'} {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K'}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.CenterTorusPointEvaluation.constantCoeffAlgHom_distinguishedPowerSeries_eq (S : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.PolydiscData V F₀ N X' P) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.constantCoeffAlgHom S.c.n) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries S.boundaryValue S.h) = S.j (S.c.C.equation p) := by
  show MvPowerSeries.constantCoeff (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries S.boundaryValue S.h) = _
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.PolydiscData.boundaryValue, ← S.phi, S.powerSeriesExt_compatible.1]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.CenterTorusPointEvaluation.isDistinguished_constantCoeffAlgHom_distinguishedPowerSeries (S : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.PolydiscData V F₀ N X' P) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.constantCoeffAlgHom S.c.n) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries S.boundaryValue S.h)) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.CenterTorusPointEvaluation.constantCoeffAlgHom_distinguishedPowerSeries_eq]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished V S.c.n S.c.S S.c.C S.j S.τ S.lift.2.1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.CenterTorusPointEvaluation.constantCoeffAlgHom_mem_span_untiltGenerator (S : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.PolydiscData V F₀ N X' P) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.constantCoeffAlgHom S.c.n) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries S.boundaryValue S.h) ∈ Ideal.span {P.ξ} := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.CenterTorusPointEvaluation.constantCoeffAlgHom_distinguishedPowerSeries_eq, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.span_untiltGenerator_eq_of_isChartLift S.lift]
  exact Ideal.mem_span_singleton_self _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.CenterTorusPointEvaluation.laurentSubalgebra_le_support (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V) (S : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.PolydiscData V F₀ N X' P) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra (k := k) S.c X'.v ≤ P.R := by
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra, Algebra.adjoin_le_iff]
  rintro x (((⟨s, rfl⟩ | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · exact (S.lift.2.2 s).1
  · obtain ⟨h, hn⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.exists_untiltFieldNorm_eval_boundaryMonomial hC hN S
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.inv_mem_support_of_untiltFieldNorm_ne_zero hC h (by rw [hn]; exact fun h0 => _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.boundaryValue_ne_zero S (V.eq_zero _ h0))
  · exact (S.tilt i).1
  · obtain ⟨h, hn⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.exists_untiltFieldNorm_eval_var hC hN S i
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.inv_mem_support_of_untiltFieldNorm_ne_zero hC h (by rw [hn]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.v_varTilt_ne_zero hC hN S i)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.CenterTorusPointEvaluation.isEvalAt_centerTorusPoint (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V) (S : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.PolydiscData V F₀ N X' P) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.IsEvalAt V S.c S.J S.vb X'.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.centerTorusPoint S.c.n 1) P.ξ
      (P.η.toRingHom.comp (Subalgebra.inclusion (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.CenterTorusPointEvaluation.laurentSubalgebra_le_support hC S)).toRingHom) := by
  refine ⟨fun s hs => ?_, fun i hi => ?_⟩
  · obtain ⟨h, he⟩ := S.lift.2.2 s
    refine (Eq.trans (b := P.η ⟨_, h⟩) rfl he.symm).trans ?_
    show _ = algebraMap _ _ (Ideal.Quotient.mk _ (MvPowerSeries.constantCoeff (S.J s)))
    rw [S.powerSeriesExt_compatible.1]
  · obtain ⟨h, he⟩ := S.tilt i
    refine (Eq.trans (b := P.η ⟨_, h⟩) rfl he).trans ?_
    simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.centerTorusPoint]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.CenterTorusPointEvaluation.wittVectorResidue_laurentValue_ne_zero (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V) (S : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.PolydiscData V F₀ N X' P) {E : K' → _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentGaussNorm.LaurentPowerSeries p O S.c.n l} (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.IsLaurentRepresentation S E)
    (hRaL : S.toricChartRing ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra (k := k) S.c X'.v) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.wittVectorResidue V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentValue (E S.f) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.centerTorusPoint S.c.n 1)) ≠ 0 := by
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.untiltNorm_eq_one_iff V P.dist]
  have h1 := hE S.f S.fT (hRaL S.fT) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.centerTorusPoint S.c.n 1) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.isOpenUnitBallPoint_constantCoeffAlgHom V _) P.ξ P.dist (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.CenterTorusPointEvaluation.constantCoeffAlgHom_mem_span_untiltGenerator S) _
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.CenterTorusPointEvaluation.isEvalAt_centerTorusPoint hC S)
  have hfP : S.f ∈ P.R := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.CenterTorusPointEvaluation.laurentSubalgebra_le_support hC S (hRaL S.fT)
  have h2 := S.fP
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint.seminorm at h2
  rw [dif_pos hfP] at h2
  have h3 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V P.ξ (P.η ⟨S.f, hfP⟩) = 1 := by exact_mod_cast h2
  have h4 : P.η ⟨S.f, hfP⟩ = _ := h1
  rw [h4, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.untiltFieldNorm_algebraMap_mk hC P.dist] at h3
  exact h3

end
end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.normEvalEqOneAtBallPoint_of_existsLaurentRepresentation {k : Type u} [CommRing k] (hEv : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.ExistsEvalAtBallPoint k) (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.ToricChartLeLaurentSubalgebra k) (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.ExistsLaurentRepresentation k) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.NormEvalEqOneAtBallPoint k := by
  intro hloc K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V _ hac hCy F₀ N l X' hp hb P hP S q hq ξ hξ hmem e he hf
  classical
  obtain ⟨E, hE⟩ := hL hloc K K' p O V hac hCy F₀ N l X' hp hb P hP S
  have hRaL := hR hloc K K' p O V hac hCy F₀ N l X' hp hb P hP S
  have hEvS := hEv hloc K K' p O V hac hCy F₀ N l X' hp hb P hP S
  obtain ⟨dd, hdd⟩ := S.fhom
  have h1 := hE S.f S.fT hf q hq ξ hξ hmem e he
  rw [h1, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.untiltFieldNorm_algebraMap_mk hCy hξ, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.untiltNorm_eq_one_iff V hξ, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.wittVectorResidue_laurentValue_eq_residueFunction V E S.f q hq,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.residueFunction_eq_mul_unitMonomial_of_mem_piece S hE hRaL hEvS (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.CenterTorusPointEvaluation.isDistinguished_constantCoeffAlgHom_distinguishedPowerSeries S) dd S.fT hdd]
  refine mul_ne_zero ?_ (Units.ne_zero _)
  have h0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.CenterTorusPointEvaluation.wittVectorResidue_laurentValue_ne_zero hCy S hE hRaL
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.wittVectorResidue_laurentValue_eq_residueFunction V E S.f _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.isOpenUnitBallPoint_constantCoeffAlgHom V _)] at h0
  simpa [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.centerTorusPoint, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.residueUnits_one] using h0

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.CenterTorusPointEvaluation.DistinguishedPowerSeries
