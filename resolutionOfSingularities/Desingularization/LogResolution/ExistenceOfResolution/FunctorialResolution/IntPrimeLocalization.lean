import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.Generators
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IntLocalizationAtPrime
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization
universe u

section

section

abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.intPrimeComplement (p : ℕ) [Fact p.Prime] (A : Type u) [CommRing A] : Submonoid A :=
  Algebra.algebraMapSubmonoid A (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IntegerLocalization.primeIdeal p).primeCompl

end

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization (p : ℕ) [Fact p.Prime] (A : Type u) [CommRing A] : Type u := Localization (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.intPrimeComplement p A)

variable (p : ℕ) [Fact p.Prime] (A : Type u) [CommRing A]

noncomputable instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.instCommRingIntPrimeLocalization : CommRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p A) :=
  inferInstanceAs (CommRing (Localization (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.intPrimeComplement p A)))

noncomputable instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.instAlgebraIntPrimeLocalization : Algebra A (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p A) :=
  inferInstanceAs (Algebra A (Localization (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.intPrimeComplement p A)))

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.instIsLocalizationIntPrimeLocalization : IsLocalization (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.intPrimeComplement p A) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p A) :=
  inferInstanceAs (IsLocalization (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.intPrimeComplement p A) (Localization (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.intPrimeComplement p A)))

noncomputable instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.instAlgebraIntPrimeLocalizationOverLocalInt : Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p A) :=
  (IsLocalization.map (M := (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IntegerLocalization.primeIdeal p).primeCompl) (S := _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (T := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.intPrimeComplement p A) (Q := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p A)
    (algebraMap ℤ A) (fun m hm => ⟨m, hm, rfl⟩)).toAlgebra

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.instIsScalarTowerIntLocalIntIntPrimeLocalization : IsScalarTower ℤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p A) :=
  ⟨fun x y z => by simp [Algebra.smul_def, mul_assoc]⟩

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.instIsScalarTowerIntIntPrimeLocalization : IsScalarTower ℤ A (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p A) :=
  ⟨fun x y z => by simp [Algebra.smul_def, mul_assoc]⟩

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.isScalarTower_int_localInt_intPrimeLocalization : @IsScalarTower ℤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p A) Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
  IsScalarTower.of_algebraMap_eq' (RingHom.ext_int _ _)

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.isScalarTower_int_base_intPrimeLocalization : @IsScalarTower ℤ A (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p A) Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
  IsScalarTower.of_algebraMap_eq' (RingHom.ext_int _ _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.intPrimeLocalization_isPushout : Algebra.IsPushout ℤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) A (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p A) :=
  (Algebra.isPushout_of_isLocalization (R := ℤ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IntegerLocalization.primeIdeal p).primeCompl (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) A (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p A)).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.intPrimeLocalization_finiteType [Algebra.FiniteType ℤ A] : Algebra.FiniteType (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p A) := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.intPrimeLocalization_isPushout p A
  exact Algebra.FiniteType.equiv inferInstance (Algebra.IsPushout.equiv ℤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) A (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p A))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.intPrimeLocalization_mul_eq_prime {t s : A} (h : t * s = (p : A)) :
    algebraMap A (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p A) t * algebraMap A (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p A) s = (p : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p A) := by
  rw [← map_mul, h, map_natCast]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization
