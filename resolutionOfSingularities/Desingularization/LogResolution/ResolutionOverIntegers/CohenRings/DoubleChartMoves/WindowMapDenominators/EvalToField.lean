import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.IntegrallyClosedAdjoin
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses NNReal
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase)
open Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators (IsIntegrallyClosedIn)
universe u
namespace EvalToField
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] {p : ℕ} [Fact p.Prime] {mt : ℕ} {t : Fin mt → k}
variable {F₀ : InvertibleBoundaryVariety k K 0 p t} {l : ℕ} {X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'} {V : PointSpace k K'} {R : Subalgebra k K'}

theorem evalToField_C (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartAtPoint p F₀ X' V R) (a : D.cB.A) : evalToField D (MvPolynomial.C a) = algebraMap K K' (a : K) := by
  simp [evalToField]

theorem evalToField_X (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartAtPoint p F₀ X' V R) (a : Fin l) : evalToField D (MvPolynomial.X a) = X'.v a := by simp [evalToField]

theorem eq_zero_of_evalToField_eq_zero (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartAtPoint p F₀ X' V R) (x : MvPolynomial (Fin l) D.cB.A) (hx : evalToField D x = 0) : x = 0 := by
  rw [evalToField, MvPolynomial.coe_eval₂Hom, ← MvPolynomial.eval₂_map] at hx
  have hm : MvPolynomial.map D.cB.A.val.toRingHom x = 0 := by
    apply X'.indep
    rw [map_zero, MvPolynomial.aeval_def]
    exact hx
  exact MvPolynomial.map_injective _ Subtype.val_injective (hm.trans (map_zero _).symm)

theorem adjoin_range_evalToField (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartAtPoint p F₀ X' V R) :
    Algebra.adjoin k (Set.range (evalToField D)) =
      Algebra.adjoin k (((mapToExtensionField (K' := K') D.cB.A : Subalgebra k K') : Set K') ∪ Set.range X'.v) := by
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨x, rfl⟩
    show evalToField D x ∈ _
    induction x using MvPolynomial.induction_on with
    | C s =>
      rw [evalToField_C]
      exact Algebra.subset_adjoin (Or.inl (Subalgebra.mem_map.2 ⟨_, s.2, rfl⟩))
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | mul_X a n ha =>
      rw [map_mul, evalToField_X]
      exact mul_mem ha (Algebra.subset_adjoin (Or.inr ⟨n, rfl⟩))
  · rw [Algebra.adjoin_le_iff]
    rintro y (hy | ⟨a, rfl⟩)
    · obtain ⟨b, hb, rfl⟩ := Subalgebra.mem_map.1 hy
      exact Algebra.subset_adjoin ⟨MvPolynomial.C ⟨b, hb⟩, evalToField_C D _⟩
    · exact Algebra.subset_adjoin ⟨MvPolynomial.X a, evalToField_X D a⟩

theorem isIntegrallyClosedIn_adjoin_range_evalToField (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartAtPoint p F₀ X' V R) : Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.IsIntegrallyClosedIn k (Algebra.adjoin k (Set.range (evalToField D))) := by
  rw [adjoin_range_evalToField]
  exact Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.integrallyClosedAdjoinIndependent k K K' D.cB.A X'.v X'.indep X'.gen D.cB.chart.2.2

theorem exists_eq_evalToField_div (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartAtPoint p F₀ X' V R) (x : K') :
    ∃ a b : MvPolynomial (Fin l) D.cB.A, evalToField D b ≠ 0 ∧ x = evalToField D a / evalToField D b := by
  let T : IntermediateField K K' :=
    { carrier := {y | ∃ a b : MvPolynomial (Fin l) D.cB.A, evalToField D b ≠ 0 ∧ y = evalToField D a / evalToField D b}
      mul_mem' := by
        rintro _ _ ⟨a, b, hb, rfl⟩ ⟨c, d, hd, rfl⟩
        exact ⟨a * c, b * d, by rw [map_mul]; exact mul_ne_zero hb hd, by rw [map_mul, map_mul, div_mul_div_comm]⟩
      add_mem' := by
        rintro _ _ ⟨a, b, hb, rfl⟩ ⟨c, d, hd, rfl⟩
        exact ⟨a * d + b * c, b * d, by rw [map_mul]; exact mul_ne_zero hb hd, by
          rw [div_add_div _ _ hb hd, map_add, map_mul, map_mul, map_mul]⟩
      algebraMap_mem' := by
        intro r
        obtain ⟨a, ha, b, hb, hb0, rfl⟩ := D.cB.chart.2.1 r
        refine ⟨MvPolynomial.C ⟨a, ha⟩, MvPolynomial.C ⟨b, hb⟩, ?_, ?_⟩
        · rw [evalToField_C]
          exact (map_ne_zero (algebraMap K K')).2 hb0
        · rw [evalToField_C, evalToField_C, map_div₀]
      inv_mem' := by
        rintro _ ⟨a, b, hb, rfl⟩
        by_cases ha : evalToField D a = 0
        · exact ⟨0, 1, by rw [map_one]; exact one_ne_zero, by rw [ha, zero_div, inv_zero, map_zero, zero_div]⟩
        · exact ⟨b, a, ha, by rw [inv_div]⟩ }
  have hle : IntermediateField.adjoin K (Set.range X'.v) ≤ T := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact ⟨MvPolynomial.X i, 1, by rw [map_one]; exact one_ne_zero, by rw [evalToField_X, map_one, div_one]⟩
  have hx : x ∈ IntermediateField.adjoin K (Set.range X'.v) := by rw [X'.gen]; trivial
  exact hle hx

theorem exists_evalToField_eq_of_mem_adjoin (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartAtPoint p F₀ X' V R) {y : K'}
    (hy : y ∈ Algebra.adjoin k ((algebraMap K K' '' (D.cB.A : Set K)) ∪ Set.range X'.v)) :
    ∃ x, evalToField D x = y := by
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with ⟨b, hb, rfl⟩ | ⟨a, rfl⟩
    · exact ⟨MvPolynomial.C ⟨b, hb⟩, evalToField_C D _⟩
    · exact ⟨MvPolynomial.X a, evalToField_X D a⟩
  | algebraMap c =>
    exact ⟨MvPolynomial.C ⟨algebraMap k K c, D.cB.A.algebraMap_mem c⟩,
      by rw [evalToField_C, IsScalarTower.algebraMap_apply k K K']⟩
  | add y z _ _ hy hz =>
    obtain ⟨a, rfl⟩ := hy
    obtain ⟨b, rfl⟩ := hz
    exact ⟨a + b, map_add _ _ _⟩
  | mul y z _ _ hy hz =>
    obtain ⟨a, rfl⟩ := hy
    obtain ⟨b, rfl⟩ := hz
    exact ⟨a * b, map_mul _ _ _⟩

end EvalToField
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading
