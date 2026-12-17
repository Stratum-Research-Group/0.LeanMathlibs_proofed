import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartLiftsToPowerSeries.PowerSeriesLiftData.PowerSeriesLiftData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittChartNorms.NormsOfCoordinates
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TeichmullerExpansion.TeichmullerExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.BallParametrization
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedOfRegular
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittChartNorms.FiniteTypeGenerators
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittChartNorms.ulift_int_ringHom_ext {R : Type*} [Ring R] (f g : ULift.{u} ℤ →+* R) : f = g := by
  have key : f.comp (ULift.ringEquiv.symm : ℤ ≃+* ULift.{u} ℤ).toRingHom =
      g.comp (ULift.ringEquiv.symm : ℤ ≃+* ULift.{u} ℤ).toRingHom := RingHom.ext_int _ _
  ext x
  exact RingHom.congr_fun key x.down

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittChartNorms.localizedInt_ringHom_ext {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] (f g : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* R) : f = g :=
  IsLocalization.ringHom_ext (_root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittChartNorms.ulift_int_ringHom_ext _ _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittChartNorms.exists_generators_of_finiteType {p : ℕ} [Fact p.Prime] {A B : Type u} [CommRing A] [CommRing B] (Φ : A →+* B)
    (fA : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* A) (fB : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* B) (hB : fB.FiniteType) :
    ∃ (r : ℕ) (gen : Fin r → B), ∀ x : B, ∃ P : MvPolynomial (Fin r) A, MvPolynomial.eval₂ Φ gen P = x := by
  let _ := fB.toAlgebra
  obtain ⟨r, g, hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 hB
  refine ⟨r, fun i => g (MvPolynomial.X i), fun x => ?_⟩
  obtain ⟨P, rfl⟩ := hg x
  refine ⟨P.map fA, ?_⟩
  rw [MvPolynomial.eval₂_map]
  have e : Φ.comp fA = fB := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittChartNorms.localizedInt_ringHom_ext _ _
  rw [e]
  conv_rhs => rw [MvPolynomial.aeval_unique g]
  rw [MvPolynomial.aeval_def]
  rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittChartNorms.FiniteTypeGenerators
