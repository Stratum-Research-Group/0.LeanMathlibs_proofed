import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.UntiltNormOfMonomials
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ClosedPolydisc
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ClosedPolydiscSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.EvaluationToField
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.LaurentSubalgebraPresentation
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.LaurentSubalgebraPresentationSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.EvaluationAtBallPoints
open scoped BigOperators
open NNReal
section
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.existsEvalAtBallPoint (k : Type u) [CommRing k] : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.ExistsEvalAtBallPoint k := by
  intro hk K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V _ _ _ F₀ N l X' _ _ P _ S q hq ξ hξ hΦ
  haveI := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V ξ hξ).2.1
  obtain ⟨φS, hφS⟩ : ∃ φS : S.c.S →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ,
      ∀ s, φS s = algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ) (Ideal.Quotient.mk _ (q.2.1 (S.J s))) :=
    ⟨(algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ)).comp ((Ideal.Quotient.mk _).comp (q.2.1.toRingHom.comp S.J)),
      fun _ => rfl⟩
  have hker : ∀ s ∈ RingHom.ker S.c.σ, φS s = 0 := by
    intro s hs
    rw [S.c.ker, Ideal.mem_span_singleton] at hs
    obtain ⟨t, rfl⟩ := hs
    have hΦ' : q.2.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries (∏ i, S.τ i ^ S.c.C.α i) S.h) ∈ Ideal.span {ξ} := hΦ
    rw [map_mul, hφS, S.phi, Ideal.Quotient.eq_zero_iff_mem.mpr hΦ', map_zero, zero_mul]
  obtain ⟨φA, hφA⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.exists_lift_of_surjective_of_ker_le_ker S.c.σ S.c.surj φS hker
  have hπ0 : φA (S.c.σ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.boundaryMonomial S.c)) ≠ 0 := by
    rw [hφA, hφS]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.algebraMap_mk_ne_zero_of_untiltNorm_ne_zero V hξ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.untiltNorm_eval_monomial_ne_zero V S.c.C S.j S.τ S.J S.lift.2.1 S.powerSeriesExt_compatible q.1 q.2.1 hq hξ)
  have hπK : ((S.c.σ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.boundaryMonomial S.c) : S.c.A) : K) ≠ 0 := by
    intro h
    have : S.c.σ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.boundaryMonomial S.c) = 0 := Subtype.ext h
    exact hπ0 (by rw [this, map_zero])
  obtain ⟨w, hw⟩ : ∃ w : Fin l → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ, ∀ i, w i =
      algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ) (Ideal.Quotient.mk _ (WittVector.teichmuller p (S.vb i * q.2.2 i))) :=
    ⟨_, fun _ => rfl⟩
  have hw0 : ∀ i, w i ≠ 0 := by
    intro i
    rw [hw]
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.algebraMap_mk_ne_zero_of_untiltNorm_ne_zero V hξ
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.untiltNorm_teichmuller_mul_unit_ne_zero V hξ _ (q.2.2 i)
    intro hb
    obtain ⟨hR, hη⟩ := S.tilt i
    apply S.vne i
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint.seminorm
    rw [dif_pos hR, hη, hb, WittVector.teichmuller_zero, map_zero, map_zero]
    exact_mod_cast ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V P.ξ P.dist).2.2.2.2.1 0).mpr rfl
  obtain ⟨e, heC, heX⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.exists_laurentSubalgebra_lift S.c.A (S.c.σ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.boundaryMonomial S.c)) X'.v hπK X'.indep φA w hπ0 hw0
  obtain ⟨e', he'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.exists_algHom_toRingHom_eq_of_isLocalization_int hk (e.comp (Subalgebra.inclusion (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.laurentSubalgebra_eq_presentation_boundaryMonomial S.c X'.v).le).toRingHom)
  refine ⟨e', ?_, ?_⟩
  · intro s hs
    rw [he', RingHom.comp_apply]
    have : (Subalgebra.inclusion (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.laurentSubalgebra_eq_presentation_boundaryMonomial S.c X'.v).le).toRingHom ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.sectionToField S.c s, hs⟩ =
        _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.evalToLaurentSubalgebra S.c.A (S.c.σ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.boundaryMonomial S.c)) X'.v (MvPolynomial.C (S.c.σ s)) :=
      Subtype.ext (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.evalToField_C _ _ _).symm
    rw [this, heC, hφA, hφS]
  · intro i hi
    rw [he', RingHom.comp_apply]
    have : (Subalgebra.inclusion (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.laurentSubalgebra_eq_presentation_boundaryMonomial S.c X'.v).le).toRingHom ⟨X'.v i, hi⟩ =
        _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.evalToLaurentSubalgebra S.c.A (S.c.σ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.boundaryMonomial S.c)) X'.v (MvPolynomial.X i) :=
      Subtype.ext (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.evalToField_X _ _ _).symm
    rw [this, heX, hw]

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.EvaluationAtBallPoints
