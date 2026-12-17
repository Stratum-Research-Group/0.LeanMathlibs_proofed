import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentGaussNorm.PolydiscPointsAndLaurentSeries
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.BoundaryMonomials
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.LaurentOfPolynomial
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.ToricChartNormBound
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.UnitFactors
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.UntiltFieldNorm
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ChartPolynomialEvaluationSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ClosedPolydisc
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ClosedPolydiscSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.LaurentValueBound
open scoped BigOperators
open NNReal
section
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {ξ : WittVector p O}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.untiltFieldNorm_prod (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) {ι : Type*} (s : Finset ι)
    (f : ι → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ (∏ i ∈ s, f i) = ∏ i ∈ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.untiltFieldNorm_one hC hN hξ]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.untiltFieldNorm_mul hC hξ, ih]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.mul_right_cancel_of_untiltFieldNorm_ne_zero (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (y w z : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ) (hz : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ z ≠ 0)
    (h : y * z = w * z) : y = w := by
  have h1 : (y - w) * z = 0 := by rw [sub_mul, h, sub_self]
  have h2 := congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ) h1
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.untiltFieldNorm_mul hC hξ, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.untiltFieldNorm_zero hC hξ] at h2
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact sub_eq_zero.mp ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.norm_eq_zero_iff hC hξ _).mp h3)
  · exact absurd h3 hz
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  [Algebra k (WittVector p O)]
variable {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {F₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K 0} {N l : ℕ} {X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K'} {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K'}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.isDistinguished_map_distinguishedPowerSeries (S : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.PolydiscData V F₀ N X' P) (ε : Fin S.c.n → O)
    (ψ : MvPowerSeries (Fin S.c.n) (WittVector p O) →ₐ[WittVector p O] WittVector p O) (hq : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V ε ψ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries S.boundaryValue S.h)) := by
  have h1 := (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.ballPointIsLiftAndChartDistEqRadius V S.c.n S.c.S S.c.C S.j S.τ S.J ε ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.isPointLift S) S.powerSeriesExt_compatible hq).1
  have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished V S.c.n S.c.S S.c.C _ S.τ h1
  have h3 : (ψ.toRingHom.comp S.J) (S.c.C.equation p) = ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries S.boundaryValue S.h) := by
    simp [S.phi, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.PolydiscData.boundaryValue]
  rwa [h3] at h2

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.uniformizerPowMulVarProdPow (S : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.PolydiscData V F₀ N X' P) (M D : ℕ) : O := S.boundaryValue ^ M * (∏ j, S.vb j) ^ D

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.v_uniformizerPowMulVarProdPow_ne_zero (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V) (S : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.PolydiscData V F₀ N X' P) (M D : ℕ) :
    V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.uniformizerPowMulVarProdPow S M D) ≠ 0 := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.uniformizerPowMulVarProdPow, map_mul, map_pow, map_pow, map_prod]
  refine mul_ne_zero (pow_ne_zero _ fun h => _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.boundaryValue_ne_zero S (V.eq_zero _ h)) (pow_ne_zero _ ?_)
  exact Finset.prod_ne_zero_iff.mpr fun j _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.v_varTilt_ne_zero hC hN S j

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.eval_evalPolynomial_eq (S : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.PolydiscData V F₀ N X' P) {ξ : WittVector p O} (e : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra (k := k) S.c X'.v →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ)
    (a : K') (hL : a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra (k := k) S.c X'.v) (B : MvPolynomial (Fin l) S.c.S) (M D : ℕ)
    (hB : a * _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.sectionToField S.c (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.boundaryMonomial S.c) ^ M * (∏ i, X'.v i) ^ D = _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.evalChartPolynomial S.c X'.v B) :
    e ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.evalChartPolynomial S.c X'.v B, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.evalChartPolynomial_mem_laurentSubalgebra S.c X'.v B⟩ = e ⟨a, hL⟩ * e ⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.sectionToField_mem_laurentSubalgebra S.c X'.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.boundaryMonomial S.c)⟩ ^ M *
      (∏ j, e ⟨X'.v j, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.apply_mem_laurentSubalgebra S.c X'.v j⟩) ^ D := by
  have : (⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.evalChartPolynomial S.c X'.v B, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.evalChartPolynomial_mem_laurentSubalgebra S.c X'.v B⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra (k := k) S.c X'.v) =
      ⟨a, hL⟩ * ⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.sectionToField_mem_laurentSubalgebra S.c X'.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.boundaryMonomial S.c)⟩ ^ M * (∏ j, ⟨X'.v j, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.apply_mem_laurentSubalgebra S.c X'.v j⟩) ^ D := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, SubmonoidClass.coe_finsetProd]
    exact hB.symm
  rw [this, map_mul, map_mul, map_pow, map_pow, map_prod]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.untiltNorm_laurentValue_le (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V) (hN : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltNormIsValuation V) (S : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.PolydiscData V F₀ N X' P) (hP : P ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltTube X'.F X'.F.X)
    (hR : S.toricChartRing ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra (k := k) S.c X'.v)
    (hEv : ∀ q : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentGaussNorm.PolydiscPoint p O S.c.n l, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V q.1 q.2.1 → ∀ ξ : WittVector p O, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ →
      q.2.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries S.boundaryValue S.h) ∈ Ideal.span {ξ} →
        ∃ e : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentSubalgebra (k := k) S.c X'.v →ₐ[k] _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.IsEvalAt V S.c S.J S.vb X'.v q ξ e.toRingHom)
    (a : K') (ha : a ∈ S.toricChartRing) (B : MvPolynomial (Fin l) S.c.S) (M D : ℕ)
    (hB : a * _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.sectionToField S.c (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.boundaryMonomial S.c) ^ M * (∏ i, X'.v i) ^ D = _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.evalChartPolynomial S.c X'.v B)
    (q : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentGaussNorm.PolydiscPoint p O S.c.n l) (hq : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V q.1 q.2.1) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (q.2.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.distinguishedPowerSeries S.boundaryValue S.h)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentValue (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.laurentOfPolynomial S.c S.J S.vb B) q) ≤ V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.uniformizerPowMulVarProdPow S M D) := by
  have hξ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.isDistinguished_map_distinguishedPowerSeries S q.1 q.2.1 hq
  obtain ⟨e, he⟩ := hEv q hq _ hξ (Ideal.subset_span rfl)
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.eval_evalPolynomial_eq_laurentValue S.c S.J S.vb X'.v q _ e.toRingHom he B
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.eval_evalPolynomial_eq S e.toRingHom a (hR ha) B M D hB] at h1
  have h2 := congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V _) h1
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.untiltFieldNorm_algebraMap_mk hC hξ, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.untiltFieldNorm_mul hC hξ, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.untiltFieldNorm_mul hC hξ, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.untiltFieldNorm_pow hC hN hξ, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.untiltFieldNorm_pow hC hN hξ, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.untiltFieldNorm_prod hC hN hξ,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.untiltFieldNorm_boundaryMonomial_of_isEvalAt hC hN S hξ he] at h2
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.untiltFieldNorm_var_of_isEvalAt hC hN S hξ he] at h2
  rw [← h2, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.uniformizerPowMulVarProdPow, map_mul, map_pow, map_pow, map_prod]
  have h3 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.untiltFieldNorm_toricChartRing_le_one hC hN S hP hR hξ he a ha
  calc _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V _ (e.toRingHom ⟨a, hR ha⟩) * V.v S.boundaryValue ^ M * (∏ j, V.v (S.vb j)) ^ D
      ≤ 1 * V.v S.boundaryValue ^ M * (∏ j, V.v (S.vb j)) ^ D := by gcongr
    _ = V.v S.boundaryValue ^ M * (∏ j, V.v (S.vb j)) ^ D := by rw [one_mul]
end

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.LaurentValueBound
