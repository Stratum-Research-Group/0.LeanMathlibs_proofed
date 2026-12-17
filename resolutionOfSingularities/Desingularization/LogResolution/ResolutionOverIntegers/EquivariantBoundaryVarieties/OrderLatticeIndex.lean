import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.OrderFunction
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RelabelLattice
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.OrderLattice
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.CommutativeAlgebraAndCones.RationalCones
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

noncomputable def orderLattice (π : IdealSheaf k K) (S : Set (Subalgebra k K)) (M : Set K) : AddSubgroup (S → ℤ) :=
  AddSubgroup.closure ((fun m (ξ : S) => ord π ξ.1 m) '' M)

theorem monomialLattice_eq_orderLattice (V : PointSpace k K) (π : IdealSheaf k K) (R : Subalgebra k K) : monomialLattice V π R = orderLattice π (components V π R) (boundaryMonoid π R) := rfl

theorem index_orderLattice_dvd (π : IdealSheaf k K) : ∀ (S S' : Set (Subalgebra k K)) (_ : S = S') (M M' : Set K),
    (∀ m ∈ M', ∃ m₀ ∈ M, ∀ ξ ∈ S, ord π ξ m = ord π ξ m₀) → (orderLattice π S M).index ∣ (orderLattice π S' M').index := by
  intro S S' h M M' hM
  subst h
  apply AddSubgroup.index_dvd_of_le
  rw [orderLattice, AddSubgroup.closure_le]
  rintro x ⟨m, hm, rfl⟩
  obtain ⟨m₀, hm₀, he⟩ := hM m hm
  apply AddSubgroup.subset_closure
  exact ⟨m₀, hm₀, funext fun ξ => (he ξ.1 ξ.2).symm⟩

theorem orderLattice_index_congr (π : IdealSheaf k K) : ∀ (S S' : Set (Subalgebra k K)) (_ : S = S') (M : Set K),
    (orderLattice π S M).index = (orderLattice π S' M).index ∧ ((orderLattice π S M).FiniteIndex ↔ (orderLattice π S' M).FiniteIndex) := by
  intro S S' h M
  subst h
  exact ⟨rfl, Iff.rfl⟩

noncomputable def extendWeightByZero {V W : PointSpace k K} {π : IdealSheaf k K} {η R : Subalgebra k K} (w : components V π η → ℚ)
    (j : components W π R) : ℚ := by
  classical
  exact if h : j.1 ∈ components V π η then w ⟨j.1, h⟩ else 0

theorem weightedOrderSum_eq_sum_extendWeightByZero {V W : PointSpace k K} {π : IdealSheaf k K} {η R : Subalgebra k K} (hsub : components V π η ⊆ components W π R)
    [Fintype (components W π R)] (w : components V π η → ℚ) (m : K) :
    weightedOrderSum V π η w m = ∑ j : components W π R, extendWeightByZero w j * (ord π j.1 m : ℚ) := by
  classical
  let F : Subalgebra k K → ℚ := fun ξ => (if h : ξ ∈ components V π η then w ⟨ξ, h⟩ else 0) * (ord π ξ m : ℚ)
  have e1 : weightedOrderSum V π η w m = ∑ᶠ ξ : components V π η, F ξ := by
    unfold weightedOrderSum
    apply finsum_congr
    intro ξ
    simp [F, ξ.2]
  rw [e1, finsum_set_coe_eq_finsum_mem]
  rw [finsum_mem_inter_support_eq' F (components V π η) (components W π R) ?_]
  · rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype]
    apply Finset.sum_congr rfl
    intro j _
    simp [F, extendWeightByZero]
  · intro x hx
    constructor
    · intro h
      exact hsub h
    · intro _
      by_contra hn
      exact hx (by simp [F, hn])

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution.OrderLattice
