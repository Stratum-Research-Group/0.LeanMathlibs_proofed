import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.FirstHomologyCotangent.Cotangent
open Algebra Polynomial
open scoped TensorProduct
universe u w
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.CohomologicalFlatness

variable {A B B' : Type u} [CommRing A] [CommRing B] [CommRing B'] [Algebra A B] [Algebra A B'] [Algebra B B']
  [IsScalarTower A B B']

theorem firstHomologyCotangentMap_injective_of_ext (P : Extension.{w} A B) {z : B'} {g : B[X]} (h : IsMonomorphism B B' z g) :
    Function.Injective ((Extension.H1Cotangent.map (extensionHom P h)).liftBaseChange B') := by
  have hfl := h.flat
  have key : ∀ x, Extension.h1Cotangentι ((Extension.H1Cotangent.map (extensionHom P h)).liftBaseChange B' x)
      = (Extension.Cotangent.map (extensionHom P h)).liftBaseChange B' (LinearMap.lTensor B' Extension.h1Cotangentι x) := by
    intro x
    induction x with
    | tmul a b => simp <;> rfl
    | add a b ha hb => simp only [map_add, ha, hb]
  intro x y hxy
  apply Module.Flat.lTensor_preserves_injective_linearMap (M := B') _ Extension.h1Cotangentι_injective
  apply cotangent_injective P h
  rw [← key, ← key, hxy]

theorem IsMonomorphism.inj (A : Type u) {B B' : Type u} [CommRing A] [CommRing B] [CommRing B'] [Algebra A B] [Algebra A B'] [Algebra B B']
    [IsScalarTower A B B'] {z : B'} {g : B[X]} (h : IsMonomorphism B B' z g) : Function.Injective (baseFirstCohomology A B B') := by
  let P := (Generators.self A B).toExtension
  have : FormallySmooth A (extension P h).Ring :=
    have : FormallySmooth A P.Ring := inferInstanceAs (FormallySmooth A (MvPolynomial B A))
    (FormallySmooth.comp A P.Ring P.Ring[X] :)
  have : FormallySmooth A (Generators.self A B').toExtension.Ring := inferInstanceAs (FormallySmooth A (MvPolynomial B' A))
  let ψ : (Generators.self A B').toExtension.Hom (extension P h) := Extension.defaultHom A B' (extension P h)
  have hψ : Function.Injective (Extension.H1Cotangent.map ψ) := by
    rw [← Extension.H1Cotangent.equivOfFormallySmooth_toLinearMap ψ]
    exact LinearEquiv.injective _
  have hcomp : (Extension.H1Cotangent.map ψ) ∘ₗ baseFirstCohomology A B B' = (Extension.H1Cotangent.map (extensionHom P h)).liftBaseChange B' := by
    rw [baseFirstCohomology, LinearMap.comp_liftBaseChange]
    congr 1
    rw [H1Cotangent.map, ← Extension.H1Cotangent.map_comp, Extension.H1Cotangent.map_eq]
  refine Function.Injective.of_comp (f := Extension.H1Cotangent.map ψ) ?_
  rw [← LinearMap.coe_comp, hcomp]
  exact firstHomologyCotangentMap_injective_of_ext P h

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.CohomologicalFlatness
