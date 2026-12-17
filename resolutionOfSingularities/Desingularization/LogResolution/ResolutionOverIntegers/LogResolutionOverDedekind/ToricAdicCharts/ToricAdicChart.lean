import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.ToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartStructure
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ClassSumNonunitMonomialIdeal
open scoped BigOperators
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity

universe u w

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts

structure ToricAdicChartPair (p : ℕ) {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (c : ℕ) (S : Type w) [CommRing S]
    extends ToricFPair p Q c S where
  α : Q
  g : S
  isAdicComplete : IsAdicComplete (Ideal.span {(p : S), χ (Multiplicative.ofAdd α)}) S

namespace ToricAdicChartPair

def uniformizerCharacter {p r c : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {S : Type w} [CommRing S] (T : ToricAdicChartPair p Q c S) : S :=
  T.χ (Multiplicative.ofAdd T.α)

noncomputable def boundaryEquation {p r c : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {S : Type w} [CommRing S] (T : ToricAdicChartPair p Q c S) : S :=
  (p : S) - T.uniformizerCharacter * T.g

end ToricAdicChartPair

structure AdicCompletionChart {p r c : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {S : Type w} [CommRing S] (T : ToricAdicChartPair p Q c S)
    (R : Type u) [CommRing R] (πI : Ideal R) where
  ι : R →+* S ⧸ Ideal.span {T.boundaryEquation}
  hπ : πI.map ι = Ideal.span {Ideal.Quotient.mk _ T.uniformizerCharacter}
  modπ : ∀ m : ℕ, (∀ s : S, ∃ x : R, ∃ z : S,
      Ideal.Quotient.mk _ s - ι x = Ideal.Quotient.mk _ (T.uniformizerCharacter ^ m * z)) ∧
    ∀ x : R, (∃ z : S, ι x = Ideal.Quotient.mk _ (T.uniformizerCharacter ^ m * z)) → x ∈ πI ^ m
  ch0 : ∀ q : Q, ∃ x : R, ι x = Ideal.Quotient.mk _ (T.χ (Multiplicative.ofAdd q))

structure ToricAdicChart {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] (p : ℕ) (A : Subalgebra Λ K) {r : ℕ}
    (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (α β : Fin r → ℤ) where
  toric : IsToric Q
  αmem : α ∈ Q
  βint : IsInterior Q β
  noeth : IsNoetherianRing A
  c : ℕ
  y : Fin c → K
  ymem : ∀ i, y i ∈ A
  emem : ∀ q ∈ Q, unitMonomial e q ∈ A
  S : Type u
  [instCommRingChartRing : CommRing S]
  T : ToricAdicChartPair p Q c S
  hα : (T.α : Fin r → ℤ) = α
  O : AdicCompletionChart T A (Ideal.span {(⟨unitMonomial e α, emem α αmem⟩ : A)})
  echi : ∀ q : Q, O.ι ⟨unitMonomial e q, emem q q.2⟩ = Ideal.Quotient.mk _ (T.χ (Multiplicative.ofAdd q))
  ey : ∀ i, O.ι ⟨y i, ymem i⟩ = Ideal.Quotient.mk _ (T.y i)

attribute [instance] ToricAdicChart.instCommRingChartRing

def IsCentredShrunk {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] (R A : Subalgebra Λ K) {r : ℕ}
    (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) : Prop :=
  IsSharp Q ∧ (∀ q ∈ Q, q ≠ 0 → unitMonomial e q ∈ nonUnitsIn R) ∧
  ∀ φ : (Fin r → ℤ) →+ ℤ, (∀ q ∈ Q, 0 ≤ φ q) → (∃ q ∈ Q, φ q ≠ 0) → ∀ R' ∈ spec A,
    (∀ q ∈ Q, φ q ≠ 0 → unitMonomial e q ∈ nonUnitsIn R') →
    ∃ η ∈ spec A, R' ≤ η ∧ R ≤ η ∧ ∀ q ∈ Q, φ q ≠ 0 → unitMonomial e q ∈ nonUnitsIn η

def IsGoodBoundaryPoint {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] (p : ℕ) (π : IdealSheaf Λ K) {m : ℕ}
    (D : Fin m → Set (Subalgebra Λ K)) (R : Subalgebra Λ K) : Prop :=
  IsChartPoint R ∧ (((1 : K) ∈ π R ∧ IsSncWithDivisors π D R) ∨
    ∃ (A : Subalgebra Λ K) (r : ℕ) (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (α β : Fin r → ℤ),
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ R ∈ spec A ∧ Nonempty (ToricAdicChart p A Q e α β) ∧ IsBoundaryCompatibleChart π D A e α β ∧ unitMonomial e α ∈ nonUnitsIn R)

def HasLogCoordinatesOnUnitLocus {k K : Type u} [CommRing k] [Field K] [Algebra k K] (π : IdealSheaf k K) {m : ℕ} (D : Fin m → Set (Subalgebra k K))
    (A : Subalgebra k K) {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (α : Fin r → ℤ) : Prop :=
  ∀ R ∈ spec A, IsUnitIn R (unitMonomial e α) → ∃ C : LogCoordinates R (boundaryIdealWithDivisors π D R), (∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i) ∧
    ∃ (t : Fin C.r → Fin r → ℤ) (φ : Fin C.r → ((Fin r → ℤ) →+ ℤ)), (∀ i, t i ∈ Q) ∧
      (∀ i, Desingularization.LogResolution.BirationalAlgebra.ToricFans.IsFacetFunctional (Q : Set (Fin r → ℤ)) (φ i)) ∧ (∀ i, ∀ q ∈ Q, IsUnitIn R (unitMonomial e q) → φ i q = 0) ∧
      (∀ i j, φ i (t j) = if i = j then 1 else 0) ∧
      (∀ a ∈ Q, ∃ (c : Fin C.r → ℕ) (f₁ f₂ : Fin r → ℤ), f₁ ∈ Q ∧ f₂ ∈ Q ∧ IsUnitIn R (unitMonomial e f₁) ∧
        IsUnitIn R (unitMonomial e f₂) ∧ a + f₂ = f₁ + ∑ i, c i • t i) ∧
      (∀ i, IsUnitIn R ((C.e i : K) / unitMonomial e (t i))) ∧
      (∀ i, ∃ j, ∃ O ∈ D j, R ≤ O ∧ unitMonomial e (t i) ∈ nonUnitsIn O ∧ ∀ i', i' ≠ i → IsUnitIn O (unitMonomial e (t i'))) ∧
      ∀ j, ∀ O ∈ D j, R ≤ O → ∃ i, unitMonomial e (t i) ∈ nonUnitsIn O

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts
