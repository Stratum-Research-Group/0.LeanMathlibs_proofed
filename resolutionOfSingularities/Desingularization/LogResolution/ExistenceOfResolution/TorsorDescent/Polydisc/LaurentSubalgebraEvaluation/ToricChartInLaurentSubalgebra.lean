import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.UntiltNormOfMonomials
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeFrames
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ClosedPolydisc
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ClosedPolydiscSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.EvaluationToField
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.IntegralLaurentSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.IntegralLaurentSubalgebraSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.LaurentSubalgebraPresentationSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.ToricChartInLaurentSubalgebra
open scoped BigOperators
open NNReal
section
universe u

section
section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.untiltNorm_prod_coord_pow_ne_zero (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (j : S →+* WittVector p O)
    (τ : Fin n → O) (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C j τ) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (j (∏ i, C.coord i ^ C.α i)) ≠ 0 := by
  obtain ⟨h1, h2, -⟩ := hj
  change _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.untiltNormMonoidHom V hξ (j (∏ i, C.coord i ^ C.α i)) ≠ 0
  simp only [map_prod, map_pow]
  rw [Finset.prod_ne_zero_iff]
  intro i _
  by_cases hi : i ∈ C.xs
  · obtain ⟨w, hw, he⟩ := h1 i hi
    have hτ : τ i ≠ 0 := fun h0 => h2 (Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [h0]; exact zero_pow (by have := C.α_pos i hi; omega)))
    apply pow_ne_zero
    change _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ (j (C.coord i)) ≠ 0
    rw [he, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ).2.1, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ).1]
    exact mul_ne_zero (fun h => hτ (V.eq_zero _ h)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.untiltNorm_ne_zero_of_isUnit V hξ hw)
  · rw [C.α_zero i hi, pow_zero]
    exact one_ne_zero

variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] [Algebra k (WittVector p O)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.boundaryMonomial_ne_zero {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {F₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K 0} {N l : ℕ} {X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K'} {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K'}
    (S : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.PolydiscData V F₀ N X' P) : ((S.c.σ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.boundaryMonomial S.c) : S.c.A) : K) ≠ 0 := by
  intro h0
  obtain ⟨hR, hη⟩ := S.lift.2.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.boundaryMonomial S.c)
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.algebraMap_mk_ne_zero_of_untiltNorm_ne_zero V P.dist (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.untiltNorm_prod_coord_pow_ne_zero V S.c.C S.j S.τ S.lift.2.1 P.dist)
  change algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ) (Ideal.Quotient.mk _ (S.j (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.boundaryMonomial S.c))) = 0
  rw [hη]
  have : (⟨_, hR⟩ : P.R) = 0 :=
    Subtype.ext (by change (IsScalarTower.toAlgHom k K K') _ = 0; rw [h0, map_zero])
  rw [this, map_zero]

end
end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.toricChartLeLaurentSubalgebra (k : Type u) [CommRing k] : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.ToricChartLeLaurentSubalgebra k := by
  intro hk K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V _ _ _ F₀ N l X' _ _ P _ S
  have hπ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.boundaryMonomial_ne_zero S
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.laurentSubalgebra_eq_presentation_boundaryMonomial]
  have hB : Algebra.adjoin k (((_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.mapToExtensionField (K' := K') S.c.A : Subalgebra k K') : Set K') ∪ (S.E : Set K')) ≤
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.laurentSubalgebra S.c.A (S.c.σ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.boundaryMonomial S.c)) X'.v := by
    apply Algebra.adjoin_le
    rintro y (hy | hy)
    · obtain ⟨a, ha, rfl⟩ := Subalgebra.mem_map.mp hy
      exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨⟨a, ha⟩, rfl⟩)))
    · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.mem_laurentSubalgebra_of_isLaurentMonomial S.c X'.v hπ y (S.mono y hy)
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.PolydiscData.toricChartRing _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.toricChart _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization
  apply Algebra.adjoin_le
  intro x hx
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.mem_laurentSubalgebra_of_isIntegral _ _ _ hπ X'.indep X'.gen S.c.chart.2.2 x
    (IsIntegral.map_of_comp_eq (Subalgebra.inclusion hB).toRingHom (RingHom.id K') rfl hx)

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.ToricChartInLaurentSubalgebra
