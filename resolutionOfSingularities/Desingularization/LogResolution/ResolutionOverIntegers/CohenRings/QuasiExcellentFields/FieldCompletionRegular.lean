import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.QuasiExcellentResolution
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.LocalResolutionReduction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.OpenRegularLocusGeneric
open IsLocalRing TensorProduct

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GenericRegularityOfFields

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

noncomputable def completionEquivOfIsField {A : Type u} [CommRing A] [IsLocalRing A] (hA : IsField A) :
    A ≃ₐ[A] CohenStructureAndGRings.LocalCompletion A :=
  haveI : IsAdicComplete (maximalIdeal A) A := by
    rw [(isField_iff_maximalIdeal_eq).1 hA]; infer_instance
  AdicCompletion.ofAlgEquiv (maximalIdeal A)

theorem isRegularLocalRing_localization_of_isField {T : Type u} [CommRing T] (hT : IsField T) (Q : Ideal T) [Q.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime Q) := by
  let _ := hT.toField
  obtain rfl : Q = ⊥ := Ideal.eq_bot_of_prime Q
  exact GeometricallyRegularFibers.RegularLocusOpen.bot_mem_regularLocus T

theorem isRegularAlgebra_localCompletion_of_isField {A : Type u} [CommRing A] [IsLocalRing A] (hA : IsField A) :
    IsRegularAlgebra A (CohenStructureAndGRings.LocalCompletion A) := by
  let e := completionEquivOfIsField hA
  refine ⟨Module.Flat.of_linearEquiv e.symm.toLinearEquiv, fun P _ K _ _ _ _ _ => ?_⟩
  let f : CohenStructureAndGRings.LocalCompletion A ⊗[A] K ≃+* K :=
    ((Algebra.TensorProduct.congr e.symm AlgEquiv.refl).trans (Algebra.TensorProduct.lid A K)).toRingEquiv
  have hF : IsField (CohenStructureAndGRings.LocalCompletion A ⊗[A] K) := f.toMulEquiv.isField (Field.toIsField K)
  exact ⟨isNoetherianRing_of_ringEquiv K f.symm, fun Q _ => isRegularLocalRing_localization_of_isField hF Q⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GenericRegularityOfFields
