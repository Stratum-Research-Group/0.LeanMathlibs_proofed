import Foliation.Curves.LocalToGlobal.KummerGrading
import Foliation.Curves.GlobalStep.VeryGoodPointStatements

universe u

namespace Foliation.AllRanks.Local.GradedData

open Curves.LocalToGlobal Statement.CompleteModels IsLocalRing

structure KummerGradedState (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (O : Subalgebra k K)
    (L : Type u) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] where
  r : ℕ
  m : ℕ
  one_le_m : 1 ≤ m
  n : Fin r → L
  pow_eq_base : ∀ i, ∃ g ∈ O, n i ^ m = algebraMap K L g
  root_ne_zero : ∀ i, n i ≠ 0
  ζ : L
  hζ : IsPrimitiveRoot ζ m
  adjoin_eq_top : IntermediateField.adjoin K (insert ζ (Set.range n)) = ⊤
  normalLocalRing : Subalgebra k L
  normalLocalRing_eq_localization : ∃ M : Ideal (integralClosure (O.map (IsScalarTower.toAlgHom k K L)) L), M.IsMaximal ∧
    (normalLocalRing : Set L) = {x | ∃ a b : integralClosure (O.map (IsScalarTower.toAlgHom k K L)) L, b ∉ M ∧
      x = (a : L) / (b : L)}
  isRegularLocalRing : IsRegularLocalRing normalLocalRing
  root_mem_nonunit : ∀ i, n i ∈ normalLocalRing ∧ IsNonunitIn (normalLocalRing : Set L) (n i)
  roots_independent_mod_sq : ∀ c : Fin r → L, (∀ i, c i ∈ normalLocalRing) → (∑ i, c i * n i) ∈ Curves.GlobalStep.maximalIdealSqSet normalLocalRing →
    ∀ i, IsNonunitIn (normalLocalRing : Set L) (c i)
  inertia : Subgroup (L ≃ₐ[K] L)
  finite_inertia : Finite inertia
  inertia_sub_nonunit : ∀ σ ∈ inertia, ∀ x ∈ normalLocalRing, HasNoInverseIn normalLocalRing.toSubring (σ x - x)
  monomial_mem_base_iff : ∀ a, kummerMonomial n a ∈ Set.range (algebraMap K L) ↔ a ∈ kummerCharacterKernel root_ne_zero inertia

end Foliation.AllRanks.Local.GradedData
