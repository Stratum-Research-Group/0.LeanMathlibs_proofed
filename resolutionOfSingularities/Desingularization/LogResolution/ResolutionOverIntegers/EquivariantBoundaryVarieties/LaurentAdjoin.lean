import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.AdjoinElement
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.Stability
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LaurentAdjoin
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Polynomial
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']

def laurentAdjoin (A : Subalgebra k K) (u : K') : Subalgebra k K' :=
  Algebra.adjoin k (((mapToExtensionField (K' := K') A : Subalgebra k K') : Set K') ∪ {u, u⁻¹})

theorem adjoinElement_le_laurentAdjoin (A : Subalgebra k K) (u : K') : adjoinElement A u ≤ laurentAdjoin A u :=
  Algebra.adjoin_mono (Set.union_subset_union_right _ (Set.singleton_subset_iff.2 (Set.mem_insert _ _)))

theorem laurentAdjoin_le_normalization (A : Subalgebra k K) (u : K') : laurentAdjoin A u ≤ normalization (laurentAdjoin A u) :=
  RadiusTorsor.le_normalization _

noncomputable def toAdjoinHom (A : Subalgebra k K) (u : K') : A →+* adjoinElement A u :=
  (CubeVariety.inclusionToExtension (K' := K') A).codRestrict (adjoinElement A u) (fun a => CubeVariety.mapToExtensionField_le_adjoinElement A u (CubeVariety.algebraMap_mem_mapToExtensionField a.2))

noncomputable def toNormalizedLaurentHom (A : Subalgebra k K) (u : K') : A →+* normalization (laurentAdjoin A u) :=
  (CubeVariety.inclusionToExtension (K' := K') A).codRestrict (normalization (laurentAdjoin A u))
    (fun a => laurentAdjoin_le_normalization A u (adjoinElement_le_laurentAdjoin A u (CubeVariety.mapToExtensionField_le_adjoinElement A u (CubeVariety.algebraMap_mem_mapToExtensionField a.2))))

theorem coe_toNormalizedLaurentHom_apply (A : Subalgebra k K) (u : K') (a : A) : ((toNormalizedLaurentHom A u a : normalization (laurentAdjoin A u)) : K') = algebraMap K K' a :=
  rfl

theorem mem_laurentAdjoin_self (A : Subalgebra k K) (u : K') : u ∈ laurentAdjoin A u := Algebra.subset_adjoin (Or.inr (Set.mem_insert _ _))
theorem inv_mem_laurentAdjoin (A : Subalgebra k K) (u : K') : u⁻¹ ∈ laurentAdjoin A u :=
  Algebra.subset_adjoin (Or.inr (Set.mem_insert_of_mem _ rfl))

end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']

theorem ne_zero_of_transcendental {u : K'} (hu : Transcendental K u) : u ≠ 0 := fun h => hu (h ▸ isAlgebraic_zero)

theorem isLocalization_laurentAdjoin (A : Subalgebra k K) {u : K'} (hu : Transcendental K u) :
    letI : Algebra (adjoinElement A u) (laurentAdjoin A u) := (Subalgebra.inclusion (adjoinElement_le_laurentAdjoin A u)).toRingHom.toAlgebra
    IsLocalization (Submonoid.powers (⟨u, CubeVariety.mem_adjoinElement_self A u⟩ : adjoinElement A u)) (laurentAdjoin A u) := by
  letI : Algebra (adjoinElement A u) (laurentAdjoin A u) := (Subalgebra.inclusion (adjoinElement_le_laurentAdjoin A u)).toRingHom.toAlgebra
  have hu0 := ne_zero_of_transcendental hu
  have hunit : IsUnit (⟨u, mem_laurentAdjoin_self A u⟩ : laurentAdjoin A u) :=
    ⟨⟨⟨u, mem_laurentAdjoin_self A u⟩, ⟨u⁻¹, inv_mem_laurentAdjoin A u⟩, Subtype.ext (mul_inv_cancel₀ hu0),
      Subtype.ext (inv_mul_cancel₀ hu0)⟩, rfl⟩
  rw [isLocalization_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    have : algebraMap (adjoinElement A u) (laurentAdjoin A u) ((⟨u, CubeVariety.mem_adjoinElement_self A u⟩ : adjoinElement A u) ^ n) =
        (⟨u, mem_laurentAdjoin_self A u⟩ : laurentAdjoin A u) ^ n := by
      rw [map_pow]; rfl
    rw [this]; exact hunit.pow n
  · intro z
    obtain ⟨N, P, hP⟩ := RadiusTorsor.exists_mul_pow_eq_eval₂_of_mem_adjoin hu0 z.2
    refine ⟨(⟨P.eval₂ (CubeVariety.inclusionToExtension A) u, CubeVariety.eval₂_mem_adjoinElement A u P⟩, ⟨⟨u, CubeVariety.mem_adjoinElement_self A u⟩ ^ N, N, rfl⟩), ?_⟩
    apply Subtype.ext
    have h1 : (((⟨u, CubeVariety.mem_adjoinElement_self A u⟩ : adjoinElement A u) ^ N : adjoinElement A u) : K') = u ^ N := by simp
    show (z : K') * (((⟨u, CubeVariety.mem_adjoinElement_self A u⟩ : adjoinElement A u) ^ N : adjoinElement A u) : K') = P.eval₂ (CubeVariety.inclusionToExtension A) u
    rw [h1]; exact hP
  · intro x y h
    obtain rfl : x = y := Subalgebra.inclusion_injective (adjoinElement_le_laurentAdjoin A u) h
    exact ⟨1, rfl⟩

theorem exists_isPrime_le_comap_toNormalizedLaurentHom_eq {A : Subalgebra k K} (hA : IsNormalAffineChart A) {u : K'} (hu : Transcendental K u)
    (Q : Ideal (normalization (laurentAdjoin A u))) [Q.IsPrime] (p : Ideal A) [p.IsPrime] (hpQ : p ≤ Q.comap (toNormalizedLaurentHom A u)) :
    ∃ P ≤ Q, P.IsPrime ∧ P.comap (toNormalizedLaurentHom A u) = p := by
  have hA1C : adjoinElement A u ≤ laurentAdjoin A u := adjoinElement_le_laurentAdjoin A u
  have hCB : laurentAdjoin A u ≤ normalization (laurentAdjoin A u) := laurentAdjoin_le_normalization A u
  letI : Algebra A (adjoinElement A u) := (toAdjoinHom A u).toAlgebra
  letI : Algebra (adjoinElement A u) (laurentAdjoin A u) := (Subalgebra.inclusion hA1C).toRingHom.toAlgebra
  letI : Algebra (laurentAdjoin A u) (normalization (laurentAdjoin A u)) := (Subalgebra.inclusion hCB).toRingHom.toAlgebra
  letI : Algebra (adjoinElement A u) (normalization (laurentAdjoin A u)) := (Subalgebra.inclusion (hA1C.trans hCB)).toRingHom.toAlgebra
  letI : Algebra A (normalization (laurentAdjoin A u)) := (toNormalizedLaurentHom A u).toAlgebra
  haveI : IsScalarTower (adjoinElement A u) (laurentAdjoin A u) (normalization (laurentAdjoin A u)) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower A (adjoinElement A u) (normalization (laurentAdjoin A u)) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsIntegrallyClosed A := CubeVariety.isIntegrallyClosed_of_isNormalAffineChart hA
  let e := CubeVariety.polynomialEquivAdjoin A hu
  have heC : ∀ a : A, e (Polynomial.C a) = toAdjoinHom A u a := fun a => Subtype.ext (eval₂_C _ _)
  let e' : A[X] ≃ₗ[A] adjoinElement A u :=
    { e.toAddEquiv with
      map_smul' := fun a P => by
        change e (a • P) = toAdjoinHom A u a * e P
        rw [Polynomial.smul_eq_C_mul, map_mul, heC] }
  haveI : Module.Free A (adjoinElement A u) := Module.Free.of_equiv e'
  haveI : Algebra.HasGoingDown A (adjoinElement A u) := inferInstance
  haveI := isLocalization_laurentAdjoin A hu
  haveI : Module.Flat (adjoinElement A u) (laurentAdjoin A u) :=
    IsLocalization.flat (laurentAdjoin A u) (Submonoid.powers (⟨u, CubeVariety.mem_adjoinElement_self A u⟩ : adjoinElement A u))
  haveI : IsIntegrallyClosed (adjoinElement A u) := IsIntegrallyClosed.of_equiv e
  haveI : IsIntegrallyClosed (laurentAdjoin A u) := isIntegrallyClosed_of_isLocalization (laurentAdjoin A u)
    (Submonoid.powers (⟨u, CubeVariety.mem_adjoinElement_self A u⟩ : adjoinElement A u)) (by
      rw [Submonoid.powers_le]
      exact mem_nonZeroDivisors_of_ne_zero (fun h => ne_zero_of_transcendental hu (congrArg Subtype.val h)))
  haveI : Algebra.HasGoingDown (adjoinElement A u) (laurentAdjoin A u) := inferInstance
  haveI : FaithfulSMul (laurentAdjoin A u) (normalization (laurentAdjoin A u)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (Subalgebra.inclusion_injective hCB)
  haveI : Algebra.IsIntegral (laurentAdjoin A u) (normalization (laurentAdjoin A u)) := ⟨fun b => by
    let f : normalization (laurentAdjoin A u) →ₐ[laurentAdjoin A u] K' :=
      { ((normalization (laurentAdjoin A u)).val : normalization (laurentAdjoin A u) →+* K') with commutes' := fun _ => rfl }
    exact (isIntegral_algHom_iff f Subtype.val_injective).1 (RadiusTorsor.isIntegral_of_mem_normalization b.2)⟩
  haveI : Algebra.HasGoingDown (laurentAdjoin A u) (normalization (laurentAdjoin A u)) := inferInstance
  haveI : Algebra.HasGoingDown (adjoinElement A u) (normalization (laurentAdjoin A u)) :=
    Algebra.HasGoingDown.trans (R := adjoinElement A u) (S := laurentAdjoin A u) (normalization (laurentAdjoin A u))
  haveI : Algebra.HasGoingDown A (normalization (laurentAdjoin A u)) :=
    Algebra.HasGoingDown.trans (R := A) (S := adjoinElement A u) (normalization (laurentAdjoin A u))
  haveI : Q.LiesOver (Q.comap (algebraMap A (normalization (laurentAdjoin A u)))) := ⟨rfl⟩
  obtain ⟨P, hPQ, hP, hPl⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := p) Q hpQ
  exact ⟨P, hPQ, hP, hPl.over.symm⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LaurentAdjoin
