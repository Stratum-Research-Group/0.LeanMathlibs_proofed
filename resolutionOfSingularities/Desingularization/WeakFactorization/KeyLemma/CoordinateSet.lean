import Desingularization.WeakFactorization.ToricChartMonomials.TotalDegree
import Desingularization.Statements
import Desingularization.LogResolution.MonomialFactorization.MonomialFactorizationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open IsLocalRing

namespace Desingularization.WeakFactorization.KeyLemma
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.ToricTowers Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncRegularity Desingularization.WeakFactorization.ToricChartMonomials

universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {X : ToricChart k K} {N : ℕ} {sg : ℤ} {R : Subalgebra k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K}

theorem mem_coordinateSet_iff (T : ToricChartData X N sg R D) (A : Finset T.UnitIndex) (io : Option (Fin T.numCoords))
    (t : Fin T.numCoords ⊕ T.UnitIndex ⊕ Fin T.numExtra) :
    t ∈ ((A.map ⟨fun j => .inr (.inl j), fun _ _ h => by simpa using h⟩) ∪
      Option.elim io ∅ (fun i => {.inl i}) : Finset (Fin T.numCoords ⊕ T.UnitIndex ⊕ Fin T.numExtra)) ↔
      (∃ j ∈ A, t = .inr (.inl j)) ∨ (∃ i, io = some i ∧ t = .inl i) := by
  cases io with
  | none =>
    simp only [Option.elim, Finset.union_empty, Finset.mem_map]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact Or.inl ⟨j, hj, rfl⟩
    · rintro (⟨j, hj, rfl⟩ | ⟨i, hi, _⟩)
      · exact ⟨j, hj, rfl⟩
      · cases hi
  | some i =>
    simp only [Option.elim, Finset.mem_union, Finset.mem_map, Finset.mem_singleton, Option.some.injEq]
    constructor
    · rintro (⟨j, hj, rfl⟩ | rfl)
      · exact Or.inl ⟨j, hj, rfl⟩
      · exact Or.inr ⟨i, rfl, rfl⟩
    · rintro (⟨j, hj, rfl⟩ | ⟨i', rfl, rfl⟩)
      · exact Or.inl ⟨j, hj, rfl⟩
      · exact Or.inr rfl

private theorem mem_nonUnits_iff_exists_maximalIdeal [IsLocalRing R] (x : K) :
    x ∈ _root_.Desingularization.LogRegularModels.nonUnits R ↔ ∃ y : R, y ∈ maximalIdeal R ∧ (y : K) = x := by
  constructor
  · rintro ⟨hx, hnu⟩
    refine ⟨⟨x, hx⟩, ?_, rfl⟩
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    apply hnu
    have hne : (⟨x, hx⟩ : R) ≠ 0 := hu.ne_zero
    have hx0 : x ≠ 0 := fun h => hne (Subtype.ext h)
    obtain ⟨u, hu'⟩ := hu
    have hmul : x * ((u⁻¹ : Rˣ) : R) = 1 := by
      have := congrArg Subtype.val (show ((u : R) * ((u⁻¹ : Rˣ) : R)) = 1 from u.mul_inv)
      rw [hu'] at this
      simpa using this
    refine ⟨hx, hx0, ?_⟩
    rw [← eq_inv_of_mul_eq_one_right hmul]
    exact ((u⁻¹ : Rˣ) : R).2
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y.2, ?_⟩
    rintro ⟨_, hne, hinv⟩
    apply (mem_nonunits_iff.mp ((mem_maximalIdeal y).mp hy))
    refine IsUnit.of_mul_eq_one (b := (⟨(y : K)⁻¹, hinv⟩ : R)) (Subtype.ext ?_)
    simp [mul_inv_cancel₀ hne]

theorem span_subset_nonUnits [IsLocalRing R] {S : Set K} (h : S ⊆ _root_.Desingularization.LogRegularModels.nonUnits R) : _root_.Desingularization.LogRegularModels.spanIn R S ⊆ _root_.Desingularization.LogRegularModels.nonUnits R := by
  intro x hx
  rw [mem_nonUnits_iff_exists_maximalIdeal]
  change x ∈ (Submodule.span R S : Submodule R K) at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact (mem_nonUnits_iff_exists_maximalIdeal x).1 (h hx)
  | zero => exact ⟨0, Ideal.zero_mem _, rfl⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨a, ha, rfl⟩ := ihx
    obtain ⟨b, hb, rfl⟩ := ihy
    exact ⟨a + b, Ideal.add_mem _ ha hb, rfl⟩
  | smul a x _ ih =>
    obtain ⟨b, hb, rfl⟩ := ih
    exact ⟨a * b, Ideal.mul_mem_left _ a hb, rfl⟩

end Desingularization.WeakFactorization.KeyLemma
