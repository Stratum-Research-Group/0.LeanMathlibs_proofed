import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.ToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.NonUnitExponents
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ReducedMonomialExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.QuotientMonomialIdeal
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.EtaleToricChartMonomials
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity
universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {p : ℕ} {A : Subalgebra k K} {r : ℕ}
  {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α β : Fin r → ℤ}

@[instance_reducible] noncomputable def algebraMonoidAlgebra (T : ToricChartWithDivisors p A Q e α β) : Algebra (AddMonoidAlgebra k Q) T.S :=
  ((algebraMap (ToricPolynomialRing k Q T.c) T.S).comp MvPolynomial.C).toAlgebra

attribute [local instance] algebraMonoidAlgebra

theorem monomial_etaleAlgebra_eq (T : ToricChartWithDivisors p A Q e α β) (q : Q) :
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial k Q T.S q = algebraMap (ToricPolynomialRing k Q T.c) T.S (toricMonomial k Q T.c q) := rfl

theorem const_etaleAlgebra_eq (T : ToricChartWithDivisors p A Q e α β) (a : k) :
    const k Q T.S a = algebraMap (ToricPolynomialRing k Q T.c) T.S (toricConst k Q T.c a) := rfl

theorem embedding_mem (T : ToricChartWithDivisors p A Q e α β) (s : T.S) : T.σ s ∈ A := by
  have h : T.σ s ∈ Set.range T.σ := ⟨s, rfl⟩
  rw [T.range] at h
  exact h

noncomputable def toChart (T : ToricChartWithDivisors p A Q e α β) : T.S →+* A := T.σ.codRestrict A (embedding_mem T)

@[simp] theorem coe_toChart (T : ToricChartWithDivisors p A Q e α β) (s : T.S) : ((toChart T s : A) : K) = T.σ s := rfl

noncomputable def comapPrime (T : ToricChartWithDivisors p A Q e α β) (P : Ideal A) : Ideal T.S := P.comap (toChart T)

instance instIsPrimeComapPrime (T : ToricChartWithDivisors p A Q e α β) (P : Ideal A) [P.IsPrime] : (comapPrime T P).IsPrime :=
  Ideal.comap_isPrime _ _

def chartEquation (T : ToricChartWithDivisors p A Q e α β) : T.S := (p : T.S) - T.G

theorem embedding_chartEquation (T : ToricChartWithDivisors p A Q e α β) : T.σ (chartEquation T) = 0 := by
  have h : chartEquation T ∈ RingHom.ker T.σ := by
    rw [T.ker]
    exact Ideal.mem_span_singleton_self _
  exact h

theorem embedding_ne_zero_of_mem_primeCompl (T : ToricChartWithDivisors p A Q e α β) (P : Ideal A) [P.IsPrime] (s : T.S)
    (hs : s ∈ (comapPrime T P).primeCompl) : T.σ s ≠ 0 := by
  intro h
  apply hs
  show toChart T s ∈ P
  have h0 : toChart T s = 0 := Subtype.ext h
  rw [h0]
  exact P.zero_mem

noncomputable def localizationLift (T : ToricChartWithDivisors p A Q e α β) (P : Ideal A) [P.IsPrime] : LocalizationAt (comapPrime T P) →+* K :=
  IsLocalization.lift (M := (comapPrime T P).primeCompl) (S := Localization.AtPrime (comapPrime T P)) (g := T.σ)
    (fun s => (embedding_ne_zero_of_mem_primeCompl T P s s.2).isUnit)

theorem localizationLift_algebraMap (T : ToricChartWithDivisors p A Q e α β) (P : Ideal A) [P.IsPrime] (s : T.S) :
    localizationLift T P (algebraMap T.S (LocalizationAt (comapPrime T P)) s) = T.σ s :=
  IsLocalization.lift_eq _ _

noncomputable def quotientLift (T : ToricChartWithDivisors p A Q e α β) (P : Ideal A) [P.IsPrime] : LocalizationQuotient (comapPrime T P) (chartEquation T) →+* K :=
  Ideal.Quotient.lift _ (localizationLift T P) (fun a ha => by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [map_mul, localizationLift_algebraMap, embedding_chartEquation, mul_zero])

theorem quotientLift_mk (T : ToricChartWithDivisors p A Q e α β) (P : Ideal A) [P.IsPrime] (x : LocalizationAt (comapPrime T P)) :
    quotientLift T P (Ideal.Quotient.mk _ x) = localizationLift T P x := rfl

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.EtaleToricChartMonomials
