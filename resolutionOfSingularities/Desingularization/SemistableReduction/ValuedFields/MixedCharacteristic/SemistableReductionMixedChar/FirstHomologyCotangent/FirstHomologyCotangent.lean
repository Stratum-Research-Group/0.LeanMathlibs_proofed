import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.FirstHomologyCotangent.Injectivity
open Algebra Polynomial KaehlerDifferential
open scoped TensorProduct
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.CohomologicalFlatness

theorem IsMonomorphism.firstHomologyCotangent {B B' : Type u} [CommRing B] [CommRing B'] [IsDomain B'] [Algebra B B'] {z : B'} {g : B[X]}
    (h : IsMonomorphism B B' z g) (hd : aeval z (derivative g) ≠ 0) : Subsingleton (H1Cotangent B B') := by
  letI : Algebra B[X] B' := (aeval z : B[X] →ₐ[B] B').toAlgebra
  haveI : IsScalarTower B B[X] B' :=
    IsScalarTower.of_algebraMap_eq' (aeval z : B[X] →ₐ[B] B').comp_algebraMap.symm
  have ham : ∀ f : B[X], algebraMap B[X] B' f = aeval z f := fun _ => rfl
  let E : Extension B B' :=
    { Ring := B[X], σ := fun x => (h.2.2.2 x).choose,
      algebraMap_σ := fun x => (h.2.2.2 x).choose_spec }
  have : FormallySmooth B E.Ring := inferInstanceAs (FormallySmooth B B[X])
  suffices Subsingleton E.H1Cotangent from
    E.equivH1CotangentOfFormallySmooth.symm.toEquiv.subsingleton
  rw [Extension.subsingleton_h1Cotangent, injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨⟨y, hy⟩, rfl⟩ := Extension.Cotangent.mk_surjective x
  rw [Extension.cotangentComplex_mk] at hx
  change B[X] at y
  have hy0 : aeval z y = 0 := hy
  let l : Ω[B[X]⁄B] →ₗ[B[X]] B' :=
    (Algebra.linearMap B[X] B') ∘ₗ (KaehlerDifferential.polynomialEquiv B).toLinearMap
  have h0 : l.liftBaseChange B' ((1 : B') ⊗ₜ[B[X]] D B B[X] y) = 0 := by
    have := congrArg (l.liftBaseChange B') hx
    rwa [map_zero] at this
  rw [LinearMap.liftBaseChange_tmul, one_smul] at h0
  have h1 : aeval z (derivative y) = 0 := by
    rw [← h0]; simp [l, ham]
  obtain ⟨q, rfl⟩ := h.2.2.1 y hy0
  rw [derivative_mul, map_add, map_mul, map_mul, h.2.1, zero_mul, add_zero] at h1
  obtain ⟨r, rfl⟩ := h.2.2.1 q ((mul_eq_zero.1 h1).resolve_left hd)
  rw [Extension.Cotangent.mk_eq_zero_iff, sq]
  have hg : g ∈ E.ker := h.2.1
  have : g * (g * r) = g * r * g := by ring
  change g * (g * r) ∈ E.ker * E.ker
  rw [this]
  exact Ideal.mul_mem_mul (Ideal.mul_mem_right _ _ hg) hg

theorem good_of_mono : CohomologicallyFlatOfMonomorphism.{u} :=
  fun A _ _ _ _ _ _ _ _ _ _ _ _ h hd => ⟨h.flat, h.firstHomologyCotangent hd, h.inj A⟩

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.CohomologicalFlatness
