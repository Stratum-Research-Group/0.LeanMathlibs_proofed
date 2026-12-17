import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentGaussNorm.PolydiscPointsAndLaurentSeries
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ChartPolynomialEvaluation
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ChartPolynomialEvaluationSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ClosedPolydisc
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ClosedPolydiscSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.LaurentOfPolynomial
open scoped BigOperators
open NNReal
section
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K} {U : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.laurentOfPolynomial (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) (J : c.S →+* MvPowerSeries (Fin c.n) (WittVector p O)) {l : ℕ}
    (vb : Fin l → O) (B : MvPolynomial (Fin l) c.S) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentGaussNorm.LaurentPowerSeries p O c.n l :=
  ∑ m ∈ B.support, Finsupp.single (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.castExponents m)
    (J (B.coeff m) * algebraMap (WittVector p O) _ (WittVector.teichmuller p (∏ i, vb i ^ m i)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.laurentValue_laurentOfPolynomial (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) (J : c.S →+* MvPowerSeries (Fin c.n) (WittVector p O)) {l : ℕ}
    (vb : Fin l → O) (B : MvPolynomial (Fin l) c.S) (q : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentGaussNorm.PolydiscPoint p O c.n l) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentValue (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.laurentOfPolynomial c J vb B) q = MvPolynomial.eval₂ (q.2.1.toRingHom.comp J)
      (fun i => WittVector.teichmuller p (vb i * q.2.2 i)) B := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.laurentOfPolynomial, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.laurentValue_sum, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.laurentValue_single, map_mul]
  simp only [AlgHom.commutes, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, Units.coe_prod, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.castExponents_apply, zpow_natCast, Units.val_pow_eq_pow_val,
    Units.coe_map, map_mul, map_prod, map_pow, mul_pow, Finset.prod_mul_distrib, Algebra.algebraMap_self, RingHom.id_apply]
  ring

variable [Algebra k (WittVector p O)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.eval_evalPolynomial_eq_laurentValue {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) (J : c.S →+* MvPowerSeries (Fin c.n) (WittVector p O))
    {l : ℕ} (vb : Fin l → O) (v : Fin l → K') (q : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentGaussNorm.PolydiscPoint p O c.n l) (ξ : WittVector p O)
    (e : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra (k := k) c v →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ) (he : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.IsEvalAt V c J vb v q ξ e) (B : MvPolynomial (Fin l) c.S) :
    e ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.evalChartPolynomial c v B, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.evalChartPolynomial_mem_laurentSubalgebra c v B⟩ =
      algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ) (Ideal.Quotient.mk _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentValue (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.laurentOfPolynomial c J vb B) q)) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.laurentValue_laurentOfPolynomial]
  let evL : MvPolynomial (Fin l) c.S →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra (k := k) c v :=
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.evalChartPolynomial c v).codRestrict (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra (k := k) c v) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.evalChartPolynomial_mem_laurentSubalgebra c v)
  have key : e.comp evL = (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ)).comp ((Ideal.Quotient.mk _).comp
      (MvPolynomial.eval₂Hom (q.2.1.toRingHom.comp J) (fun i => WittVector.teichmuller p (vb i * q.2.2 i)))) := by
    apply MvPolynomial.ringHom_ext
    · intro s
      have h1 : evL (MvPolynomial.C s) = ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.sectionToField c s, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.sectionToField_mem_laurentSubalgebra c v s⟩ := Subtype.ext (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.evalChartPolynomial_C c v s)
      rw [RingHom.comp_apply, h1, he.1 s (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.sectionToField_mem_laurentSubalgebra c v s)]
      simp
    · intro i
      have h1 : evL (MvPolynomial.X i) = ⟨v i, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.apply_mem_laurentSubalgebra c v i⟩ := Subtype.ext (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.evalChartPolynomial_X c v i)
      rw [RingHom.comp_apply, h1, he.2 i (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.apply_mem_laurentSubalgebra c v i)]
      simp
  exact congrArg (fun f => f B) key
end

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.LaurentOfPolynomial
