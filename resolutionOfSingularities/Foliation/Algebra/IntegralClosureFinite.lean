import Foliation.Algebra.IntegralClosureFiniteStatement

universe u

namespace Foliation.Algebra

theorem integralClosureFiniteCharZero : IntegralClosureFiniteCharZero.{u} := by
  intro P K L _ _ _ _ _ _ _ _ _ _ _ _ F _
  let C := integralClosureIn P F
  let φ : C →ₐ[P] F :=
    { toFun := fun x => ⟨x, (mem_integralClosureIn.1 x.2).2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  let _ : Algebra C F := φ.toRingHom.toAlgebra
  have : IsScalarTower P C F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsIntegralClosure C P F := by
    refine ⟨fun x y h => Subtype.ext (congrArg (fun w : F => (w : L)) h), fun {y} => ⟨fun hy => ?_, ?_⟩⟩
    · have hyL : IsIntegral P (y : L) := hy.map (F.val.restrictScalars P)
      exact ⟨⟨y, mem_integralClosureIn.2 ⟨hyL, y.2⟩⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      have hx : IsIntegral P (x : L) := (mem_integralClosureIn.1 x.2).1
      have hinj : Function.Injective (F.val.restrictScalars P) := Subtype.val_injective
      exact (isIntegral_algHom_iff _ hinj).1 hx
  exact IsIntegralClosure.finite P K F C
