import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GRingsOfFiniteType.BaseChangeFiber
open IsLocalRing TensorProduct

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GRingBaseChange

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

noncomputable def RegularFiberBaseChange.tensorBaseChangeEquiv (A B C K : Type u) [CommRing A] [CommRing B] [CommRing C] [CommRing K]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C] [Algebra A K] :
    (B ⊗[A] K) ⊗[B] C ≃+* C ⊗[A] K :=
  (Algebra.TensorProduct.comm B (B ⊗[A] K) C).toRingEquiv.trans
    (Algebra.TensorProduct.cancelBaseChange A B B C K).toRingEquiv

theorem isRegularAlgComp : IsRegularAlgComp.{u} := by
  intro A B C _ _ _ _ _ _ _ _ hAB hBC
  refine ⟨?_, ?_⟩
  · haveI := hAB.1
    haveI := hBC.1
    exact Module.Flat.trans A B C
  · intro p _ K _ _ _ _ hK
    haveI : Algebra.EssFiniteType p.ResidueField K := IntermediateField.fg_top_iff.mp hK
    haveI : Algebra.EssFiniteType A K := Algebra.EssFiniteType.comp A p.ResidueField K
    haveI : IsNoetherianRing (C ⊗[A] K) := Algebra.EssFiniteType.isNoetherianRing C _
    obtain ⟨hRn, hRreg⟩ := hAB.2 p K hK
    haveI := hRn
    let e := RegularFiberBaseChange.tensorBaseChangeEquiv A B C K
    haveI : IsNoetherianRing ((B ⊗[A] K) ⊗[B] C) := isNoetherianRing_of_ringEquiv _ e.symm
    refine ⟨inferInstance, fun Q _ => ?_⟩
    exact QuasiExcellentResolution.QuasiExcellentComparison.isRegularLocalRing_localization_of_ringEquiv e (fun P _ => RegularFiberBaseChange.isRegularLocalRing_localization_tensorProduct hBC hRreg P) Q

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GRingBaseChange
