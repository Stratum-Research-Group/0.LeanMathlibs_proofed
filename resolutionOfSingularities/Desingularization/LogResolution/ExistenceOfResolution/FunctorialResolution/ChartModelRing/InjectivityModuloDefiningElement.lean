import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.TiltsOnStrictCharts
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.InjectivityModuloDefiningElement
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.injective_localizedIntegers_to_quotient : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.InjectiveModuloDefiningElement.{u} p := by
  intro s X χ L γ hSt f
  have hdE : IsDomain (χ.S ⧸ Ideal.span {χ.C.equation p}) := hSt.2.1
  have hfl : Flat X.str := X.crs.2.2.2.1
  have het : Etale χ.c := χ.et
  have hflat : Flat (χ.c ≫ X.str) := inferInstance
  have hφ := Spec.map_preimage (χ.c ≫ X.str)
  rw [← hφ] at hflat
  have hφflat : (Spec.preimage (χ.c ≫ X.str)).hom.Flat := HasRingHomProperty.Spec_iff.mp hflat
  have heq : (Spec.preimage (χ.c ≫ X.str)).hom = (Ideal.Quotient.mk (Ideal.span {χ.C.equation p})).comp f :=
    IsLocalization.ringHom_ext (_root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealBaseChange.ringHom_ext_uliftInt _ _)
  rw [heq] at hφflat
  letI : Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (χ.S ⧸ Ideal.span {χ.C.equation p}) :=
    ((Ideal.Quotient.mk (Ideal.span {χ.C.equation p})).comp f).toAlgebra
  have : Module.Flat (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (χ.S ⧸ Ideal.span {χ.C.equation p}) := hφflat
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra ha0
  have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := χ.S ⧸ Ideal.span {χ.C.equation p})
    (mem_nonZeroDivisors_of_ne_zero ha0)
  have h1 : a • (1 : χ.S ⧸ Ideal.span {χ.C.equation p}) = a • 0 := by
    rw [Algebra.smul_def, mul_one, smul_zero]
    exact ha
  exact one_ne_zero (hreg h1)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.InjectivityModuloDefiningElement
