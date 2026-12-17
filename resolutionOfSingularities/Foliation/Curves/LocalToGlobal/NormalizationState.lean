import Foliation.Curves.LocalToGlobal.KummerGrading
import Foliation.Curves.GlobalStep.VeryGoodPointStatements
import Foliation.Statement.LocalUniformizationAfterFiniteGaloisExtensionRankOne

universe u

namespace Foliation.Curves.LocalToGlobal

open LocalToGlobal Statement.CompleteModels IsLocalRing

structure KummerCoverData (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (O : Subalgebra k K)
    (D : Derivation k K K) (l fπ : K) (L : Type u) [Field L] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L] where

  numRoots : ℕ
  exponent : ℕ
  one_le_exponent : 1 ≤ exponent

  roots : Fin numRoots → L
  roots_pow_mem : ∀ i, ∃ g ∈ O, roots i ^ exponent = algebraMap K L g
  roots_ne_zero : ∀ i, roots i ≠ 0

  ζ : L
  hζ : IsPrimitiveRoot ζ exponent
  adjoin_roots_eq_top : IntermediateField.adjoin K (insert ζ (Set.range roots)) = ⊤

  normalization : Subalgebra k L
  normalization_spec : ∃ M : Ideal (integralClosure (O.map (IsScalarTower.toAlgHom k K L)) L), M.IsMaximal ∧
    (normalization : Set L) = {x | ∃ a b : integralClosure (O.map (IsScalarTower.toAlgHom k K L)) L, b ∉ M ∧
      x = (a : L) / (b : L)}

  normalization_isRegular : IsRegularLocalRing normalization
  roots_mem_nonunit : ∀ i, roots i ∈ normalization ∧ IsNonunitIn (normalization : Set L) (roots i)
  roots_independent_mod_sq : ∀ c : Fin numRoots → L, (∀ i, c i ∈ normalization) → (∑ i, c i * roots i) ∈ GlobalStep.maximalIdealSqSet normalization →
    ∀ i, IsNonunitIn (normalization : Set L) (c i)

  inertia : Subgroup (L ≃ₐ[K] L)
  inertia_finite : Finite inertia
  inertia_sub_nonunit : ∀ σ ∈ inertia, ∀ x ∈ normalization, HasNoInverseIn normalization.toSubring (σ x - x)

  monomial_mem_range_iff : ∀ a, kummerMonomial roots a ∈ Set.range (algebraMap K L) ↔ a ∈ kummerCharacterKernel roots_ne_zero inertia

  derivationExponent : Fin numRoots → ℤ
  derivation_extension_spec : ∀ DL : Derivation k L L, (∀ a : K, DL (algebraMap K L a) = algebraMap K L (l * D a)) →
    ∃ hθ : ∀ x ∈ normalization, (kummerMonomial roots (-derivationExponent) • DL) x ∈ normalization,
      (∀ i, ∃ g ∈ normalization, (kummerMonomial roots (-derivationExponent) • DL) (roots i) = roots i * g) ∧
      Statement.RankOne.IsLogCanonical k (restrictDerivationToSubalgebra normalization (kummerMonomial roots (-derivationExponent) • DL) hθ)

  uniformizerExponent : Fin numRoots → ℕ
  uniformizerExponent_pos : ∀ i, 0 < uniformizerExponent i
  uniformizer_eq_unit_mul : ∃ u ∈ normalization, u ≠ 0 ∧ u⁻¹ ∈ normalization ∧ algebraMap K L fπ = u * ∏ i, roots i ^ uniformizerExponent i

end Foliation.Curves.LocalToGlobal
