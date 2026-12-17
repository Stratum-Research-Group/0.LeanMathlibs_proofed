import Foliation.AllRanks.Global.Assembly.ChartGlueStatements

open Foliation.Statement.CompleteModels Foliation.Statement.RationalCharts Desingularization.LogRegularModels Foliation.Compat.Torification Foliation.Curves.GlobalStep

universe u

set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Global.Assembly

theorem integralClosureFractionField : IntegralClosureFractionField.{u} := by
  intro k E _ _ _ _ _ _ K hK F sX s1 AX π A1 A f L hTC z hzL
  have hch : IsAffineChart A := hTC.1
  have hKL : K ≤ L := hTC.2.2.2.2.2.1

  haveI : IsScalarTower A K E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI hfr : IsFractionRing A K := by
    have hinj : Function.Injective (algebraMap A K) := Subtype.val_injective
    refine (isLocalization_iff _ _).2 ⟨?_, ?_, ?_⟩
    · intro ⟨d, hd⟩
      refine IsUnit.mk0 _ ?_
      intro h0
      exact (mem_nonZeroDivisors_iff_ne_zero.1 hd) (hinj (by rw [h0, map_zero]))
    · intro w
      obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hch.2.1 w
      refine ⟨(⟨a, ha⟩, ⟨⟨b, hb⟩, mem_nonZeroDivisors_of_ne_zero ?_⟩), ?_⟩
      · intro h; exact hb0 (congrArg Subtype.val h)
      · show a / b * b = a
        rw [div_mul_cancel₀ _ hb0]
    · intro x y h
      exact ⟨1, by rw [hinj h]⟩
  have hzK : IsAlgebraic K z := hK.isAlgebraic z
  have hzA : IsAlgebraic A z := (IsFractionRing.isAlgebraic_iff A K E).2 hzK
  obtain ⟨y, hy0, hyz⟩ := hzA.exists_integral_multiple

  let jA : A →+* Statement.mapToExtension K A :=
    { toFun := fun a => ⟨((a : K) : E), Subalgebra.mem_map.2 ⟨a, a.2, rfl⟩⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  letI algAT : Algebra A (Statement.mapToExtension K A) := jA.toAlgebra
  haveI : IsScalarTower A (Statement.mapToExtension K A) E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hint : ∀ w : E, IsIntegral A w → w ∈ (integralClosure (Statement.mapToExtension K A) E).restrictScalars k := fun w hw => by
    rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
    exact hw.tower_top
  have hyE : ((y : K) : E) ∈ L := hKL (y : K).2
  have hyzE : y • z = ((y : K) : E) * z := Algebra.smul_def y z
  have hy0E : ((y : K) : E) ≠ 0 := by
    intro h
    apply hy0
    apply Subtype.ext
    exact Subtype.ext h
  refine ⟨((y : K) : E) * z, ?_, ((y : K) : E), ?_, hy0E, ?_⟩
  · rw [integralClosureInField, Algebra.mem_inf]
    refine ⟨hint _ (hyzE ▸ hyz), L.mul_mem hyE hzL⟩
  · rw [integralClosureInField, Algebra.mem_inf]
    refine ⟨hint _ isIntegral_algebraMap, hyE⟩
  · field_simp

end Foliation.AllRanks.Global.Assembly
