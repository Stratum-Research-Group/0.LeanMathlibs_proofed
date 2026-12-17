import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.NormalizedReesAlgebra.FlatFractionRingMaps
universe u

section

open scoped nonZeroDivisors

attribute [local instance] MvPolynomial.algebraMvPolynomial

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.flat_mvPolynomial_of_flat (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] [Module.Flat A B] (r : ℕ) :
    Module.Flat (MvPolynomial (Fin r) A) (MvPolynomial (Fin r) B) :=
  Module.Flat.isBaseChange A (MvPolynomial (Fin r) A) B (MvPolynomial (Fin r) B)
    (Algebra.IsPushout.out (R := A) (S := MvPolynomial (Fin r) A) (R' := B) (S' := MvPolynomial (Fin r) B))

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.map_mem_nonZeroDivisors_of_flat (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] [Module.Flat A B] (r : ℕ)
    {f : MvPolynomial (Fin r) A} (hf : f ∈ (MvPolynomial (Fin r) A)⁰) :
    MvPolynomial.map (algebraMap A B) f ∈ (MvPolynomial (Fin r) B)⁰ := by
  have := _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.flat_mvPolynomial_of_flat A B r
  have hreg : IsSMulRegular (MvPolynomial (Fin r) B) f := Module.Flat.isSMulRegular_of_nonZeroDivisors hf
  refine mem_nonZeroDivisors_iff_right.mpr fun x hx => ?_
  apply hreg
  show f • x = f • (0 : MvPolynomial (Fin r) B)
  rw [smul_zero, Algebra.smul_def, MvPolynomial.algebraMap_def, mul_comm]
  exact hx

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.nonZeroDivisors_le_comap_map_of_flat (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] [Module.Flat A B] (r : ℕ) :
    (MvPolynomial (Fin r) A)⁰ ≤ ((MvPolynomial (Fin r) B)⁰).comap (MvPolynomial.map (algebraMap A B)) :=
  fun _ hf => _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.map_mem_nonZeroDivisors_of_flat A B r hf

theorem _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.exists_fractionRing_map_of_flat : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionFieldMapExistence.{u} := by
  intro A B _ _ _ _ r
  refine ⟨IsLocalization.map (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r) (MvPolynomial.map (algebraMap A B)) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.nonZeroDivisors_le_comap_map_of_flat A B r), ?_⟩
  exact IsLocalization.map_comp _

end

end Desingularization.FunctorialResolution.NormalizedReesAlgebra.FlatFractionRingMaps
