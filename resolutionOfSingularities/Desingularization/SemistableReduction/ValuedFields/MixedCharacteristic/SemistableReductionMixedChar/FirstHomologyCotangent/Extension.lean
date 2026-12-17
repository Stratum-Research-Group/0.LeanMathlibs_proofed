import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.FirstHomologyCotangent.Defs
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.FirstHomologyCotangent.FirstHomologyCriterion
open Algebra Polynomial
open scoped TensorProduct
universe u w
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.CohomologicalFlatness

variable {A B B' : Type u} [CommRing A] [CommRing B] [CommRing B'] [Algebra A B] [Algebra A B'] [Algebra B B']
  [IsScalarTower A B B']

noncomputable def IsMonomorphism.adjunction {z : B'} {g : B[X]} (h : IsMonomorphism B B' z g) : IsAdjoinRootMonic B' g where
  map := aeval z
  map_surjective := h.2.2.2
  ker_map := by
    ext f
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    exact ⟨h.2.2.1 f, fun ⟨q, hq⟩ => by rw [hq, map_mul]; erw [h.2.1]; rw [zero_mul]⟩
  monic := h.1

theorem IsMonomorphism.free {z : B'} {g : B[X]} (h : IsMonomorphism B B' z g) : Module.Free B B' :=
  Module.Free.of_basis h.adjunction.basis

theorem IsMonomorphism.flat {z : B'} {g : B[X]} (h : IsMonomorphism B B' z g) : Module.Flat B B' :=
  haveI := h.free
  inferInstance

theorem IsMonomorphism.basis_apply {z : B'} {g : B[X]} (h : IsMonomorphism B B' z g) (i : Fin g.natDegree) :
    h.adjunction.basis i = z ^ (i : ℕ) := by
  rw [IsAdjoinRootMonic.basis_apply]
  change (aeval z X) ^ (i : ℕ) = _
  rw [aeval_X]

noncomputable def evalHom (P : Extension.{w} A B) (z : B') : P.Ring[X] →ₐ[A] B' :=
  ((aeval z : B[X] →ₐ[B] B').restrictScalars A).comp (mapAlgHom (IsScalarTower.toAlgHom A P.Ring B))

theorem evalHom_apply (P : Extension.{w} A B) (z : B') (F : P.Ring[X]) :
    evalHom P z F = aeval z (F.map (algebraMap P.Ring B)) := by
  rfl

theorem evalHom_surjective (P : Extension.{w} A B) {z : B'} {g : B[X]} (h : IsMonomorphism B B' z g) :
    Function.Surjective (evalHom P z) := fun b => by
  obtain ⟨f, rfl⟩ := h.2.2.2 b
  obtain ⟨F, rfl⟩ := Polynomial.map_surjective _ P.algebraMap_surjective f
  exact ⟨F, evalHom_apply P z F⟩

noncomputable def extension (P : Extension.{w} A B) {z : B'} {g : B[X]} (h : IsMonomorphism B B' z g) : Extension.{w} A B' where
  Ring := P.Ring[X]
  algebra₂ := (evalHom P z).toAlgebra
  isScalarTower := letI := (evalHom P z).toAlgebra; IsScalarTower.of_algebraMap_eq' (evalHom P z).comp_algebraMap.symm
  σ x := (evalHom_surjective P h x).choose
  algebraMap_σ x := (evalHom_surjective P h x).choose_spec

theorem ext_algebraMap (P : Extension.{w} A B) {z : B'} {g : B[X]} (h : IsMonomorphism B B' z g) (F : P.Ring[X]) :
    algebraMap (extension P h).Ring B' F = aeval z (F.map (algebraMap P.Ring B)) := evalHom_apply P z F

noncomputable def extensionHom (P : Extension.{w} A B) {z : B'} {g : B[X]} (h : IsMonomorphism B B' z g) : P.Hom (extension P h) where
  toRingHom := (C : P.Ring →+* P.Ring[X])
  toRingHom_algebraMap := fun x => rfl
  algebraMap_toRingHom := fun x => by
    refine (ext_algebraMap P h (C x)).trans ?_
    rw [Polynomial.map_C, aeval_C]

theorem ext_ker_le (P : Extension.{w} A B) {z : B'} {g : B[X]} (h : IsMonomorphism B B' z g) (G : P.Ring[X])
    (hG : G.map (algebraMap P.Ring B) = g) :
    RingHom.ker (evalHom P z) ≤ P.ker.map C ⊔ Ideal.span {G} := by
  intro F hF
  have h0 : aeval z (F.map (algebraMap P.Ring B)) = 0 := hF
  obtain ⟨q, hq⟩ := h.2.2.1 _ h0
  obtain ⟨Q, rfl⟩ := Polynomial.map_surjective _ P.algebraMap_surjective q
  refine Submodule.mem_sup.2 ⟨F - Q * G, ?_, Q * G, Ideal.mem_span_singleton'.2 ⟨Q, rfl⟩, by ring⟩
  rw [Ideal.mem_map_C_iff]
  intro n
  change algebraMap P.Ring B _ = 0
  rw [← coeff_map, Polynomial.map_sub, Polynomial.map_mul, hq, hG, mul_comm, sub_self, coeff_zero]

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.CohomologicalFlatness
