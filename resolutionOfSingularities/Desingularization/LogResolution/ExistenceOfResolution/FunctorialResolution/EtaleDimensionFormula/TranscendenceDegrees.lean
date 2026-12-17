import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.TranscendenceDegrees
universe u v w

section

open Cardinal

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.trdeg_int_eq_of_isAlgebraic {L : Type v} {L' : Type w} [Field L] [Field L'] (f : L →+* L')
    (halg : letI := f.toAlgebra; Algebra.IsAlgebraic L L') :
    lift.{w} (Algebra.trdeg ℤ L) = lift.{v} (Algebra.trdeg ℤ L') := by
  let := f.toAlgebra
  have hsc : IsScalarTower ℤ L L' := IsScalarTower.of_algebraMap_eq (fun x => by
    show algebraMap ℤ L' x = f (algebraMap ℤ L x)
    simp)
  by_cases hinj : Function.Injective (algebraMap ℤ L)
  · have : FaithfulSMul ℤ L := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
    have : FaithfulSMul L L' := (faithfulSMul_iff_algebraMap_injective _ _).2 f.injective
    have e := lift_trdeg_add_eq ℤ L L'
    rw [trdeg_eq_zero (R := L) (A := L'), lift_zero, add_zero] at e
    exact e
  · have h2 : ¬ Function.Injective (algebraMap ℤ L') := by
      intro h
      apply hinj
      rw [IsScalarTower.algebraMap_eq ℤ L L'] at h
      exact Function.Injective.of_comp h
    rw [trdeg_eq_zero_of_not_injective hinj, trdeg_eq_zero_of_not_injective h2,
      lift_zero, lift_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.trdeg_zmod_eq_of_isAlgebraic (p : ℕ) [Fact p.Prime] {L : Type v} {L' : Type w} [Field L] [Field L']
    [Algebra (ZMod p) L] [Algebra (ZMod p) L'] (f : L →+* L')
    (halg : letI := f.toAlgebra; Algebra.IsAlgebraic L L') :
    lift.{w} (Algebra.trdeg (ZMod p) L) = lift.{v} (Algebra.trdeg (ZMod p) L') := by
  let := f.toAlgebra
  have hsc : IsScalarTower (ZMod p) L L' := IsScalarTower.of_algebraMap_eq (fun x => by
    show algebraMap (ZMod p) L' x = f (algebraMap (ZMod p) L x)
    rw [← RingHom.comp_apply]
    congr 1
    exact Subsingleton.elim _ _)
  have : FaithfulSMul (ZMod p) L :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap (ZMod p) L).injective
  have : FaithfulSMul L L' := (faithfulSMul_iff_algebraMap_injective _ _).2 f.injective
  have e := lift_trdeg_add_eq (ZMod p) L L'
  rw [trdeg_eq_zero (R := L) (A := L'), lift_zero, add_zero] at e
  exact e

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.isAlgebraic_of_ringEquiv {L : Type v} {L' : Type w} [Field L] [Field L'] (e : L ≃+* L') :
    letI := (e : L →+* L').toAlgebra; Algebra.IsAlgebraic L L' := by
  let := (e : L →+* L').toAlgebra
  refine ⟨fun y => ?_⟩
  obtain ⟨x, rfl⟩ := e.surjective y
  exact isAlgebraic_algebraMap (R := L) (A := L') x

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleDimensionFormula.TranscendenceDegrees
