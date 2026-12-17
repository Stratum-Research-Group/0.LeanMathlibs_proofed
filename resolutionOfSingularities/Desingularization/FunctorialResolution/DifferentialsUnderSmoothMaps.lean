import Mathlib
import Desingularization.FunctorialResolution.Ingredients.FlatBaseChangeProperties
import Desingularization.StatementDefinitionsSupplement
open TensorProduct

universe u

namespace Desingularization.FunctorialResolution

private lemma flat_and_projective_of_exact_of_projective {R L M C : Type*} [CommRing R]
    [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M] [AddCommGroup C] [Module R C]
    [Module.Projective R C] {f : L →ₗ[R] M} {g : M →ₗ[R] C}
    (hfg : Function.Exact f g) (hf : Function.Injective f) (hg : Function.Surjective g) :
    (Module.Flat R M → Module.Flat R L) ∧ (Module.Projective R L → Module.Projective R M) := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property g LinearMap.id hg
  obtain ⟨e, -⟩ := hfg.splitSurjectiveEquiv hf ⟨s, hs⟩
  constructor
  · intro _
    exact Module.Flat.of_retract (e.symm.toLinearMap ∘ₗ LinearMap.inl R L C)
      (LinearMap.fst R L C ∘ₗ e.toLinearMap) (LinearMap.ext fun x => by simp)
  · intro _
    exact Module.Projective.of_equiv' e.symm

private lemma free_kaehler_iff_of_formallySmooth_of_faithfullyFlat {k P Q : Type*}
    [CommRing k] [CommRing P] [CommRing Q] [Algebra k P] [Algebra k Q] [Algebra P Q]
    [IsScalarTower k P Q] [IsLocalRing P] [IsLocalRing Q] [Module.FaithfullyFlat P Q]
    [Algebra.FormallySmooth P Q] [Module.Finite P Ω[P⁄k]] [Module.Finite Q Ω[Q⁄k]] :
    Module.Free Q Ω[Q⁄k] ↔ Module.Free P Ω[P⁄k] := by
  have hinj : Function.Injective (KaehlerDifferential.mapBaseChange k P Q) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, rfl⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange k P Q x).mp hx
    rw [Subsingleton.elim y 0, map_zero]
  have key := flat_and_projective_of_exact_of_projective
    (KaehlerDifferential.exact_mapBaseChange_map k P Q) hinj
    (KaehlerDifferential.map_surjective k P Q)
  constructor
  · intro _
    have : Module.Flat Q (Q ⊗[P] Ω[P⁄k]) := key.1 inferInstance
    have : Module.Flat P Ω[P⁄k] := (Module.Flat.iff_flat_tensorProduct P Ω[P⁄k] Q).mp this
    exact Module.free_of_flat_of_isLocalRing
  · intro _
    have : Module.Projective Q Ω[Q⁄k] := key.2 inferInstance
    exact Module.free_of_flat_of_isLocalRing

theorem free_differentials_smooth_ascent : Desingularization.FunctorialResolution.Ingredients.FreeDifferentialsSmoothAscent.{u} := by
  intro k A B _ _ _ _ _ _ _ _ _ q _
  haveI : q.LiesOver (Ideal.comap (algebraMap A B) q) := ⟨rfl⟩
  letI : Algebra (Localization.AtPrime (Ideal.comap (algebraMap A B) q))
      (Localization.AtPrime q) :=
    Localization.AtPrime.algebraOfLiesOver _ q
  haveI : Algebra.FiniteType k B := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  haveI : Algebra.FormallySmooth A (Localization.AtPrime q) := Algebra.FormallySmooth.comp A B _
  haveI : Algebra.FormallySmooth (Localization.AtPrime (Ideal.comap (algebraMap A B) q))
      (Localization.AtPrime q) :=
    Algebra.FormallySmooth.localization_base (Ideal.comap (algebraMap A B) q).primeCompl
  haveI : IsLocalHom (algebraMap (Localization.AtPrime (Ideal.comap (algebraMap A B) q))
      (Localization.AtPrime q)) := by
    rw [Localization.AtPrime.IsLiesOverAlgebra.algebraMap_eq]
    exact Localization.isLocalHom_localRingHom _ _ _ _
  haveI : Module.FaithfullyFlat (Localization.AtPrime (Ideal.comap (algebraMap A B) q))
      (Localization.AtPrime q) := Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact free_kaehler_iff_of_formallySmooth_of_faithfullyFlat

end Desingularization.FunctorialResolution
