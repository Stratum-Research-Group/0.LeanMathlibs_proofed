import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentChartRings.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.BoundaryComplement
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorExistence.RootTorsorExistence
import Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NonUnitInLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IntLocalizationAtPrime
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrimeNonzeroOnDescent.StalkConditions
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrimeNonzeroOnDescent.NatCastNeZeroInStalk (p : ℕ) {X : Scheme.{u}} (x : X) : Prop := ((p : ℕ) : X.presheaf.stalk x) ≠ 0

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrimeNonzeroOnDescent.natCastNeZeroInStalk_map (p : ℕ) {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrimeNonzeroOnDescent.NatCastNeZeroInStalk p x) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrimeNonzeroOnDescent.NatCastNeZeroInStalk p (f.base x) := by
  intro h0
  apply h
  have h1 := congrArg (f.stalkMap x).hom h0
  rwa [map_natCast, map_zero] at h1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrimeNonzeroOnDescent.natCastNeZeroInStalk_of_isOpenImmersion (p : ℕ) {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] (x : X)
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrimeNonzeroOnDescent.NatCastNeZeroInStalk p (f.base x)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrimeNonzeroOnDescent.NatCastNeZeroInStalk p x := by
  intro h0
  apply h
  have h1 := congrArg (inv (f.stalkMap x)).hom h0
  rwa [map_natCast, map_zero] at h1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrimeNonzeroOnDescent.natCastNeZeroInStalk_of_flat (p : ℕ) [Fact p.Prime] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)))
    [Flat f] (x : X) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrimeNonzeroOnDescent.NatCastNeZeroInStalk p x := by
  have hf : (f.stalkMap x).hom.Flat := Flat.stalkMap f x
  have : IsDomain (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) := inferInstanceAs (IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))
  have h1 : ((p : ℕ) : Γ(Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)), ⊤)) ≠ 0 := by
    intro h0
    have h2 := congrArg (Scheme.ΓSpecIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))).hom.hom h0
    rw [map_natCast, map_zero] at h2
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.notIsUnitAndNeZeroInLocalization.{u} p).2 h2
  have hA : ((p : ℕ) : (Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))).presheaf.stalk (f.base x)) ≠ 0 := by
    intro h0
    apply h1
    apply germ_injective_of_isIntegral (Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))) (U := ⊤) (f.base x) trivial
    rw [map_natCast, map_zero]
    exact h0
  have hr := mem_nonZeroDivisors_of_ne_zero hA
  let := (f.stalkMap x).hom.toAlgebra
  have : Module.Flat _ (X.presheaf.stalk x) := hf
  have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := X.presheaf.stalk x) hr
  intro h0
  apply one_ne_zero (α := X.presheaf.stalk x)
  apply hreg
  dsimp only
  rw [smul_zero, Algebra.smul_def, mul_one, map_natCast]
  exact h0

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PrimeNonzeroOnDescent.StalkConditions
