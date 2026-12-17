import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.NagataRingProperties
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis IsLocalRing
open scoped nonZeroDivisors

namespace FiniteIntegralClosureOfFiniteType

attribute [local instance] FractionRing.liftAlgebra in
theorem isJapanese_of_charZero (D : Type u) [CommRing D] [IsDomain D] [IsNoetherianRing D] [IsIntegrallyClosed D]
    [CharZero D] : IsJapanese D := by
  intro E _ _ _ hinj _
  have : FaithfulSMul D E := (faithfulSMul_iff_algebraMap_injective D E).mpr hinj
  have : FiniteDimensional (FractionRing D) (FractionRing E) := .of_isLocalization D E D⁰
  have : Algebra.IsSeparable (FractionRing D) (FractionRing E) := inferInstance
  have : Algebra.IsIntegral D E := inferInstance
  have : IsIntegralClosure (integralClosure E (FractionRing E)) D (FractionRing E) :=
    ⟨Subtype.val_injective, fun {x} => ⟨fun hx => ⟨⟨x, hx.tower_top⟩, rfl⟩,
      fun ⟨y, hy⟩ => hy ▸ isIntegral_trans (R := D) _ y.2⟩⟩
  have : Module.Finite D (integralClosure E (FractionRing E)) :=
    IsIntegralClosure.finite D (FractionRing D) (FractionRing E) _
  exact Module.Finite.of_restrictScalars_finite D E _

theorem isJapanese_of_finite {D E : Type u} [CommRing D] [IsDomain D] [CommRing E] [IsDomain E] [Algebra D E]
    (hinj : Function.Injective (algebraMap D E)) (hfin : Module.Finite D E) (hD : IsJapanese D) : IsJapanese E := by
  intro E' _ _ _ hinj' hfin'
  let _ : Algebra D E' := ((algebraMap E E').comp (algebraMap D E)).toAlgebra
  have : IsScalarTower D E E' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact hD E' (hinj'.comp hinj) (Module.Finite.trans E E')

end FiniteIntegralClosureOfFiniteType

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings
