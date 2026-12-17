import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.GeometricRegularityCriteria
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.RegularOfFiniteProjectiveDimension
universe u

open CategoryTheory IsLocalRing TensorProduct

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

namespace RegularityDescent

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

lemma shortExact_shortComplexOfCompEqZero {R : Type u} [CommRing R] {M N L : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup L] [Module R L] (f : M →ₗ[R] N) (g : N →ₗ[R] L)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g) :
    (ModuleCat.shortComplexOfCompEqZero f g hfg.linearMap_comp_eq_zero).ShortExact where
  exact := ModuleCat.shortComplex_exact _ hfg
  mono_f := (ModuleCat.mono_iff_injective _).mpr hf
  epi_g := (ModuleCat.epi_iff_surjective _).mpr hg

theorem hasProjectiveDimensionLT_of_baseChange [IsLocalRing A] [IsNoetherianRing A] [IsLocalRing B]
    [IsLocalHom (algebraMap A B)] [Module.Flat A B] :
    ∀ (n : ℕ) (N : Type u) [AddCommGroup N] [Module A N] [Module.Finite A N],
      HasProjectiveDimensionLT (ModuleCat.of B (B ⊗[A] N)) (n + 1) →
        HasProjectiveDimensionLT (ModuleCat.of A N) (n + 1)
  | 0, N, _, _, _, h => by
    have : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
    have hp : Projective (ModuleCat.of B (B ⊗[A] N)) :=
      projective_iff_hasProjectiveDimensionLT_one.mpr h
    have : Module.Projective B (B ⊗[A] N) := (IsProjective.iff_projective _).mpr hp
    have : Module.Flat A N := Module.Flat.of_flat_tensorProduct A N B
    have : Module.Free A N := Module.free_of_flat_of_isLocalRing
    exact projective_iff_hasProjectiveDimensionLT_one.mp
      ((IsProjective.iff_projective N).mp inferInstance)
  | n + 1, N, _, _, _, h => by
    obtain ⟨P, _, _, _, _, f, hf⟩ := Module.exists_finite_presentation A N
    have hS := LinearMap.shortExact_shortComplexKer hf
    have hPp : Projective (ModuleCat.of A P) := (IsProjective.iff_projective P).mp inferInstance
    rw [hS.hasProjectiveDimensionLT_X₃_iff n hPp]
    have : Module.Finite A (LinearMap.ker f) := inferInstance
    refine hasProjectiveDimensionLT_of_baseChange n (LinearMap.ker f) ?_
    have hinj : Function.Injective ((LinearMap.ker f).subtype.baseChange B) := by
      rw [LinearMap.baseChange_eq_ltensor]
      exact Module.Flat.lTensor_preserves_injective_linearMap _ (LinearMap.ker f).injective_subtype
    have hsurj : Function.Surjective (f.baseChange B) := by
      rw [LinearMap.baseChange_eq_ltensor]
      exact LinearMap.lTensor_surjective _ hf
    have hex : Function.Exact ((LinearMap.ker f).subtype.baseChange B) (f.baseChange B) := by
      rw [LinearMap.baseChange_eq_ltensor, LinearMap.baseChange_eq_ltensor]
      exact lTensor_exact B (LinearMap.exact_subtype_ker_map f) hf
    have hS' := shortExact_shortComplexOfCompEqZero _ _ hinj hsurj hex
    have hBp : Projective (ModuleCat.of B (B ⊗[A] P)) :=
      (IsProjective.iff_projective (B ⊗[A] P)).mp inferInstance
    exact (hS'.hasProjectiveDimensionLT_X₃_iff n hBp).mp h

end RegularityDescent

theorem regularOfFlatLocalHom : RegularOfFlatLocalHom.{u} := by
  intro A B _ _ _ _ _ _ _ _ hB
  have := hB
  have h1 := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.FactorialityOfRegularLocalRings.AuslanderBuchsbaumFactoriality.hasProjectiveDimensionLT_of_isRegularLocalRing B
    (ModuleCat.of B (B ⊗[A] ResidueField A))
  have h2 := RegularityDescent.hasProjectiveDimensionLT_of_baseChange (A := A) (B := B) _ (ResidueField A) h1
  exact Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.FactorialityOfRegularLocalRings.AuslanderBuchsbaumFactoriality.isRegularLocalRing_of_hasProjectiveDimensionLT A _ h2

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings
