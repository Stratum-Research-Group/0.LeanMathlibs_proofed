import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.SchemeComparisonDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.SchemeComparisonDefsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NonUnitInLocalization
open AlgebraicGeometry
section
universe u
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.notIsUnitAndNeZeroInLocalization (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NotIsUnitAndNeZeroInLocalization.{u} p := by
  let g : ULift.{u} ℤ →+* ZMod p := (Int.castRingHom (ZMod p)).comp ULift.ringEquiv.toRingHom
  have hg : ∀ y : _root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p, IsUnit (g y) := fun y => y.2
  let L : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* ZMod p := IsLocalization.lift hg
  constructor
  · intro hu
    have h1 := hu.map L
    rw [map_natCast, ZMod.natCast_self] at h1
    exact not_isUnit_zero h1
  · have : NoZeroDivisors (ULift.{u} ℤ) :=
      Function.Injective.noZeroDivisors ULift.down ULift.down_injective rfl (fun _ _ => rfl)
    have hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p ≤ nonZeroDivisors (ULift.{u} ℤ) := by
      intro y hy
      apply mem_nonZeroDivisors_of_ne_zero
      rintro rfl
      have h3 : IsUnit (g 0) := hy
      rw [map_zero] at h3
      exact not_isUnit_zero h3
    have hinj := IsLocalization.injective (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) hS
    intro h0
    have h4 : (algebraMap (ULift.{u} ℤ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) (p : ULift.{u} ℤ) = algebraMap _ _ 0 := by
      rw [map_natCast, map_zero]; exact h0
    have h2 := hinj h4
    have h5 : ((p : ULift.{u} ℤ)).down = (0 : ULift.{u} ℤ).down := congrArg ULift.down h2
    simp at h5
    exact (Fact.out : p.Prime).ne_zero h5
end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NonUnitInLocalization
