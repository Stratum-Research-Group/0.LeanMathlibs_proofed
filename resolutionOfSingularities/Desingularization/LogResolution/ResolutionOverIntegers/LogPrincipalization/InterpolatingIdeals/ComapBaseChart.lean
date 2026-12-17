import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.InterpolatingIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.RadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ExtensionFields.LogRegularTransfer
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.LocalizedUntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

namespace ComapBaseChart

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] (hb : Function.Bijective (algebraMap K K'))

noncomputable def equivComapBase (A : Subalgebra k K') : A ≃ₐ[k] comapBase (K := K) A :=
  ((ReductionToBase.ExtensionFieldEquivalence.equivMapToExtensionField (K' := K') (comapBase (K := K) A)).trans
    (Subalgebra.equivOfEq _ _ (ReductionToBase.ExtensionFieldTransfer.mapToExtensionField_comapBase hb.2 A))).symm

theorem algebraMap_equivComapBase (A : Subalgebra k K') (a : A) :
    algebraMap K K' ((equivComapBase hb A a : comapBase (K := K) A) : K) = (a : K') := by
  have e : ((ReductionToBase.ExtensionFieldEquivalence.equivMapToExtensionField (K' := K') (comapBase (K := K) A)).trans
      (Subalgebra.equivOfEq _ _ (ReductionToBase.ExtensionFieldTransfer.mapToExtensionField_comapBase hb.2 A))) (equivComapBase hb A a) = a := by
    unfold equivComapBase
    exact AlgEquiv.apply_symm_apply _ a
  conv_rhs => rw [← e]
  rfl

end
end ComapBaseChart
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals
