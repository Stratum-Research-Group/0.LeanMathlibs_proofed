import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.GermCharts
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.GermRingChartCondition
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.GermRingCharts (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (A : Type u) [CommRing A] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) A] [Algebra.FiniteType (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) A]
    (q : Ideal A) [q.IsPrime] (Rl : Type u) [CommRing Rl] [Algebra A Rl] [IsLocalization.AtPrime Rl q]
    [IsRegularLocalRing Rl] (m : ℕ) (x : Fin m → A) (f : A) {ι : Type} (Bq : ι → Set (PrimeSpectrum A))
    (σ : {n // (⟨q, inferInstance⟩ : PrimeSpectrum A) ∈ Bq n} → Fin m),
    (∀ i, x i ∈ q) → Ideal.span (Set.range fun i => algebraMap A Rl (x i)) = maximalIdeal Rl →
    ringKrullDim Rl = m → f ∈ nonZeroDivisors A → f ∈ q → ((p : ℕ) : A) ∈ Ideal.span {f} → Function.Injective σ →
    (∀ (n : {n // (⟨q, inferInstance⟩ : PrimeSpectrum A) ∈ Bq n}) (q' : PrimeSpectrum A), q'.asIdeal ≤ q →
      (q' ∈ Bq n.1 ↔ x (σ n) ∈ q'.asIdeal)) →
    (∀ n (q' : PrimeSpectrum A), q'.asIdeal ≤ q → q' ∈ Bq n → (⟨q, inferInstance⟩ : PrimeSpectrum A) ∈ Bq n) →
    (∀ n (q' : PrimeSpectrum A), q' ∈ Bq n → f ∈ q'.asIdeal) →
    (∀ q' : PrimeSpectrum A, q'.asIdeal ≤ q → f ∈ q'.asIdeal → ∃ n, q' ∈ Bq n) →
  ∃ (n : ℕ) (S : Type u) (_ : CommRing S) (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (ψ : A →+* S ⧸ Ideal.span {C.equation p}) (h : A)
    (L : ι → Finset (Fin n)) (P : Ideal (S ⧸ Ideal.span {C.equation p})) (_ : P.IsPrime),
    h ∉ q ∧ @IsLocalization.Away A _ h (S ⧸ Ideal.span {C.equation p}) _ ψ.toAlgebra ∧ P.comap ψ = q ∧
    (∃ g : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* S, g.FiniteType) ∧
    IsDomain (Localization.AtPrime (P.comap (Ideal.Quotient.mk (Ideal.span {C.equation p}))) ⧸
      Ideal.span {((p : ℕ) : Localization.AtPrime (P.comap (Ideal.Quotient.mk (Ideal.span {C.equation p}))))}) ∧
    IsDomain (Localization.AtPrime P) ∧
    Ideal.map (algebraMap (S ⧸ Ideal.span {C.equation p}) (Localization.AtPrime P)) (Ideal.span {ψ f}) =
      Ideal.map (algebraMap (S ⧸ Ideal.span {C.equation p}) (Localization.AtPrime P)) (Ideal.span {Ideal.Quotient.mk (Ideal.span {C.equation p}) (∏ i, C.coord i ^ C.α i)}) ∧
    (∀ n, L n ⊆ C.xs ∧ ∀ P' : PrimeSpectrum (S ⧸ Ideal.span {C.equation p}), P'.asIdeal ≤ P →
      (PrimeSpectrum.comap ψ P' ∈ Bq n ↔ ∃ l ∈ L n, Ideal.Quotient.mk (Ideal.span {C.equation p}) (C.coord l) ∈ P'.asIdeal)) ∧
    (∀ l ∈ C.xs, Prime (algebraMap (S ⧸ Ideal.span {C.equation p}) (Localization.AtPrime P) (Ideal.Quotient.mk (Ideal.span {C.equation p}) (C.coord l)))) ∧
    (∀ l ∈ C.xs, ∀ l' ∈ C.xs, l ≠ l' →
      ¬ algebraMap (S ⧸ Ideal.span {C.equation p}) (Localization.AtPrime P) (Ideal.Quotient.mk (Ideal.span {C.equation p}) (C.coord l)) ∣
        algebraMap (S ⧸ Ideal.span {C.equation p}) (Localization.AtPrime P) (Ideal.Quotient.mk (Ideal.span {C.equation p}) (C.coord l')))

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictChartExistence.GermRingChartCondition
