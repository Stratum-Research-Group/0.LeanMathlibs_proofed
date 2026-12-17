import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GRingsOfFiniteType.GRingsOfFiniteType
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GRingsOfFiniteType.BaseChangeFiber
open IsLocalRing TensorProduct

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GRingBaseChange

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

theorem isRegularAlgBaseChange : IsRegularAlgBaseChange.{u} := by
  intro A R C _ _ _ _ _ _ hA
  refine ⟨?_, ?_⟩
  · haveI := hA.1
    infer_instance
  · intro q _ K _ _ _ _ hK
    let p : Ideal A := q.comap (algebraMap A R)
    letI iAK : Algebra A K := ((algebraMap R K).comp (algebraMap A R)).toAlgebra
    haveI : IsScalarTower A R K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI iqp : Algebra p.ResidueField q.ResidueField :=
      (Ideal.ResidueField.map p q (algebraMap A R) rfl).toAlgebra
    letI ipK : Algebra p.ResidueField K :=
      ((algebraMap q.ResidueField K).comp (algebraMap p.ResidueField q.ResidueField)).toAlgebra
    haveI : IsScalarTower p.ResidueField q.ResidueField K :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    haveI : IsScalarTower A p.ResidueField K := IsScalarTower.of_algebraMap_eq (fun a => by
      change algebraMap R K (algebraMap A R a) =
        algebraMap q.ResidueField K
          (Ideal.ResidueField.map p q (algebraMap A R) rfl (algebraMap A p.ResidueField a))
      rw [Ideal.ResidueField.map_algebraMap, ← IsScalarTower.algebraMap_apply R q.ResidueField K])
    have h1 := RegularFiberBaseChange.essFiniteType_residueField (B := A) q
    haveI : Algebra.EssFiniteType p.ResidueField q.ResidueField :=
      IntermediateField.fg_top_iff.mp h1
    haveI : Algebra.EssFiniteType q.ResidueField K := IntermediateField.fg_top_iff.mp hK
    haveI : Algebra.EssFiniteType p.ResidueField K :=
      Algebra.EssFiniteType.comp p.ResidueField q.ResidueField K
    obtain ⟨hn, hreg⟩ := hA.2 p K (IntermediateField.fg_top_iff.mpr inferInstance)
    let e : (R ⊗[A] C) ⊗[R] K ≃+* C ⊗[A] K := RegularFiberBaseChange.baseChangeFiberEquiv A R C K
    haveI := hn
    exact ⟨isNoetherianRing_of_ringEquiv _ e.symm,
      fun Q _ => QuasiExcellentResolution.QuasiExcellentComparison.isRegularLocalRing_localization_of_ringEquiv e.symm hreg Q⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GRingBaseChange
