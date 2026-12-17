import Desingularization.WeakFactorization.ToricTowers.WallSideData
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ToricBasisUpdate
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.ToricTowers

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

abbrev BasisIndex {X : ToricChart k K} (T0 : ToricBasis X) := Fin T0.numCoords ⊕ T0.UnitIndex ⊕ Fin T0.numExtra

theorem fin_three_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  revert x
  decide

structure KindedBasis {X : ToricChart k K} (T0 : ToricBasis X) where
  vector : BasisIndex T0 → (Fin X.dim → ℤ)
  coefficient : BasisIndex T0 → (Fin X.dim → ℤ) →ₗ[ℤ] ℤ
  kind : BasisIndex T0 → Fin 3
  weight_vector_eq_zero : ∀ t, X.weight (vector t) = 0
  dual : ∀ t t', coefficient t (vector t') = if t = t' then 1 else 0
  eq_sum_coefficient_smul : ∀ m, X.weight m = 0 → m = ∑ t, coefficient t m • vector t
  exists_unit_index_of_kind_eq_one : ∀ t, kind t = 1 → ∃ j, t = .inr (.inl j)

namespace KindedBasis
variable {X : ToricChart k K} {T0 : ToricBasis X} (P : KindedBasis T0)

open Classical in
noncomputable def unitIndices : Finset (Fin X.dim) :=
  T0.UnitIndex.filter (fun j => ∃ h : j ∈ T0.UnitIndex, P.kind (.inr (.inl ⟨j, h⟩)) = 1)

theorem mem_unitIndices {j : Fin X.dim} : j ∈ P.unitIndices ↔ ∃ h : j ∈ T0.UnitIndex, P.kind (.inr (.inl ⟨j, h⟩)) = 1 := by
  unfold unitIndices
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

noncomputable def numCoordinates : ℕ := Fintype.card {t // P.kind t = 0}
noncomputable def numFree : ℕ := Fintype.card {t // P.kind t = 2}

noncomputable def coordinateEquiv : Fin P.numCoordinates ≃ {t // P.kind t = 0} := (Fintype.equivFin _).symm
noncomputable def freeEquiv : Fin P.numFree ≃ {t // P.kind t = 2} := (Fintype.equivFin _).symm

noncomputable def sumToIndex : Fin P.numCoordinates ⊕ P.unitIndices ⊕ Fin P.numFree → BasisIndex T0
  | .inl i => (P.coordinateEquiv i).1
  | .inr (.inl j) => .inr (.inl ⟨j.1, (P.mem_unitIndices.1 j.2).1⟩)
  | .inr (.inr l) => (P.freeEquiv l).1

theorem kind_sumToIndex_coordinate (i : Fin P.numCoordinates) : P.kind (P.sumToIndex (.inl i)) = 0 := by
  exact (P.coordinateEquiv i).2
theorem kind_sumToIndex_unit (j : P.unitIndices) : P.kind (P.sumToIndex (.inr (.inl j))) = 1 := by
  exact (P.mem_unitIndices.1 j.2).2
theorem kind_sumToIndex_free (l : Fin P.numFree) : P.kind (P.sumToIndex (.inr (.inr l))) = 2 := by
  exact (P.freeEquiv l).2

theorem sumToIndex_injective : Function.Injective P.sumToIndex := by
  intro a b hab
  have hk : P.kind (P.sumToIndex a) = P.kind (P.sumToIndex b) := congrArg P.kind hab
  rcases a with i | j | l <;> rcases b with i' | j' | l' <;>
    simp only [kind_sumToIndex_coordinate, kind_sumToIndex_unit, kind_sumToIndex_free] at hk <;>
    first
    | exact absurd hk (by decide)
    | skip
  · simp only [sumToIndex] at hab
    rw [P.coordinateEquiv.injective (Subtype.ext hab)]
  · simp only [sumToIndex, Sum.inr.injEq, Sum.inl.injEq, Subtype.mk.injEq] at hab
    rw [Subtype.ext hab]
  · simp only [sumToIndex] at hab
    rw [P.freeEquiv.injective (Subtype.ext hab)]

theorem sumToIndex_surjective : Function.Surjective P.sumToIndex := by
  intro t
  rcases fin_three_cases (P.kind t) with h | h | h
  · refine ⟨.inl (P.coordinateEquiv.symm ⟨t, h⟩), ?_⟩
    simp only [sumToIndex, Equiv.apply_symm_apply]
  · obtain ⟨j, rfl⟩ := P.exists_unit_index_of_kind_eq_one t h
    exact ⟨.inr (.inl ⟨j.1, P.mem_unitIndices.2 ⟨j.2, h⟩⟩), rfl⟩
  · refine ⟨.inr (.inr (P.freeEquiv.symm ⟨t, h⟩)), ?_⟩
    simp only [sumToIndex, Equiv.apply_symm_apply]

theorem sumToIndex_bijective : Function.Bijective P.sumToIndex := by
  exact ⟨P.sumToIndex_injective, P.sumToIndex_surjective⟩

noncomputable def toricBasis : ToricBasis X where
  numCoords := P.numCoordinates
  numExtra := P.numFree
  UnitIndex := P.unitIndices
  finite_index := fun j hj => T0.finite_index j (P.mem_unitIndices.1 hj).1
  exponentVectors := fun s => P.vector (P.sumToIndex s)
  coefficients := fun s => P.coefficient (P.sumToIndex s)
  mem_maximal := fun s => P.weight_vector_eq_zero _
  dual := fun s s' => by
    rw [P.dual]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (P.sumToIndex_injective h1) h2
    · exact absurd (congrArg P.sumToIndex h2) h1
    · rfl
  span := fun m hm => by
    calc m = ∑ t, P.coefficient t m • P.vector t := P.eq_sum_coefficient_smul m hm
      _ = ∑ s, P.coefficient (P.sumToIndex s) m • P.vector (P.sumToIndex s) := (P.sumToIndex_bijective.sum_comp (fun t => P.coefficient t m • P.vector t)).symm

theorem toricBasis_unitIndices_subset : P.toricBasis.UnitIndex ⊆ T0.UnitIndex := by
  intro j hj
  exact (P.mem_unitIndices.1 hj).1

theorem toricBasis_coordinateMonomial (i : Fin P.toricBasis.numCoords) : P.toricBasis.coordinate i = X.monomial (P.vector (P.sumToIndex (.inl i))) := rfl
theorem toricBasis_unitMonomial (j : P.toricBasis.UnitIndex) : P.toricBasis.unit j = X.monomial (P.vector (P.sumToIndex (.inr (.inl j)))) := rfl
theorem toricBasis_coordinate (i : Fin P.toricBasis.numCoords) : P.toricBasis.coordShifted i = P.coefficient (P.sumToIndex (.inl i)) := rfl
theorem toricBasis_unitCoordinate (j : P.toricBasis.UnitIndex) : P.toricBasis.unitShifted j = P.coefficient (.inr (.inl ⟨j.1, (P.mem_unitIndices.1 j.2).1⟩)) := rfl

theorem toricBasis_weightZeroMonoid : P.toricBasis.exponentSet = {m | X.weight m = 0 ∧ ∀ t, P.kind t ≠ 2 → 0 ≤ P.coefficient t m} := by
  ext m
  rw [ToricBasis.exponentSet.eq_1]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hw, hc, hu⟩
    refine ⟨hw, fun t ht => ?_⟩
    obtain ⟨s, rfl⟩ := P.sumToIndex_surjective t
    rcases s with i | j | l
    · exact hc i
    · exact hu j
    · exact absurd (P.kind_sumToIndex_free l) ht
  · rintro ⟨hw, h⟩
    refine ⟨hw, fun i => ?_, fun j => ?_⟩
    · exact h (P.sumToIndex (.inl i)) fun hk => absurd ((P.kind_sumToIndex_coordinate i).symm.trans hk) (by decide)
    · exact h (P.sumToIndex (.inr (.inl j))) fun hk => absurd ((P.kind_sumToIndex_unit j).symm.trans hk) (by decide)

theorem prod_toricBasis_coordinateMonomials : ∏ i, P.toricBasis.coordinate i = ∏ t ∈ Finset.univ.filter (fun t => P.kind t = 0), X.monomial (P.vector t) := by
  rw [Finset.prod_subtype (Finset.univ.filter (fun t => P.kind t = 0)) (p := fun t => P.kind t = 0) (by simp)]
  exact Equiv.prod_comp P.coordinateEquiv (fun t => X.monomial (P.vector t.1))

end KindedBasis

end Desingularization.WeakFactorization.ToricBasisUpdate
