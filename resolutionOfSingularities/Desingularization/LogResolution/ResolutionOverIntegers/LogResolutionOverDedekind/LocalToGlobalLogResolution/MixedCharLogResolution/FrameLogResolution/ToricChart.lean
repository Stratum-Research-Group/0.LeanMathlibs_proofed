import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ToricGoodSpace
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
import Desingularization.LogResolution.LogChartAlgebra.StarSubdivision
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.ToricChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

variable (k : Type u) [CommRing k]

def ChartMonomialExpansionProperties : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (A : Subalgebra k K) (p : ℕ)
  {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (α β : Fin r → ℤ),
  p.Prime → ¬ IsUnit (p : k) → Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChart p A Q e α β → ∀ R ∈ spec A, unitMonomial e α ∈ nonUnitsIn R →
  (∀ f ∈ R, f ≠ 0 → ∃ (s : Finset (Fin r → ℤ)) (h : (Fin r → ℤ) → K), IsReducedMonomialExpansion R e Q s h ∧ f = ∑ q ∈ s, unitMonomial e q * h q) ∧
  (∀ lam : (Fin r → ℤ) →+ ℤ, (∀ q ∈ Q, 0 ≤ lam q) → (∀ q ∈ Q, IsUnitIn R (unitMonomial e q) → lam q = 0) →
    (∀ q ∈ Q, unitMonomial e q ∈ nonUnitsIn R → 0 < lam q) →
    ∃ v : K → WithTop ℤ, (∀ f ∈ R, ∀ g ∈ R, v (f * g) = v f + v g ∧ min (v f) (v g) ≤ v (f + g)) ∧
      (∀ f ∈ R, v f = ⊤ ↔ f = 0) ∧
      ∀ (s : Finset (Fin r → ℤ)) (h : (Fin r → ℤ) → K), IsReducedMonomialExpansion R e Q s h →
        v (∑ q ∈ s, unitMonomial e q * h q) = s.inf (fun q => ((lam q : ℤ) : WithTop ℤ))) ∧
  (∀ m ∈ R, m ≠ 0 → (∃ n : ℕ, unitMonomial e (n • β) / m ∈ R) → ∃ q ∈ Q, ∃ u, IsUnitIn R u ∧ m = u * unitMonomial e q) ∧
  (∀ m ∈ R, m ≠ 0 → (∃ n : ℕ, unitMonomial e (n • α) / m ∈ R) →
    ∃ q ∈ Q, (∃ (n : ℕ) (f : Fin r → ℤ), f ∈ Q ∧ IsUnitIn R (unitMonomial e f) ∧ n • α + f - q ∈ Q) ∧
      ∃ u, IsUnitIn R u ∧ m = u * unitMonomial e q) ∧
  (∀ E, IsMonoidIdeal Q E → ∀ q ∈ Q, unitMonomial e q ∈ monomialSpanOfSet R e E ↔ ∃ b ∈ Q, IsUnitIn R (unitMonomial e b) ∧ q + b ∈ E) ∧
  (∀ E E', IsMonoidIdeal Q E → IsMonoidIdeal Q E' →
    monomialSpanOfSet R e E ∩ monomialSpanOfSet R e E' = monomialSpanOfSet R e (E ∩ E') ∧
    ∀ q ∈ Q, {f | f ∈ R ∧ unitMonomial e q * f ∈ monomialSpanOfSet R e E} = monomialSpanOfSet R e {b | b ∈ Q ∧ q + b ∈ E}) ∧
  (∀ E, IsMonoidIdeal Q E → ∀ (s : Finset (Fin r → ℤ)) (h : (Fin r → ℤ) → K), IsReducedMonomialExpansion R e Q s h →
    ((∑ q ∈ s, unitMonomial e q * h q) ∈ monomialSpanOfSet R e E ↔ ∀ q ∈ s, unitMonomial e q ∈ monomialSpanOfSet R e E))

def ChartPointGoodAndSncIffFree : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (π : IdealSheaf k K) {m : ℕ}
  (D : Fin m → Set (Subalgebra k K)) (A : Subalgebra k K) (p : ℕ) {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ))
  (e : Fin r → Kˣ) (α β : Fin r → ℤ),
  p.Prime → ¬ IsUnit (p : k) → Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChart p A Q e α β → Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsBoundaryCompatibleChart π D A e α β →
  ∀ R' ∈ spec A, unitMonomial e α ∈ nonUnitsIn R' →
    Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsLogRegularWithDivisorsPrincipal π D R' ∧ (∃ C : LogCoordinates R' (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D R'),
      ∀ a ∈ C.Q, ∃ q ∈ Q, ∃ u, IsUnitIn R' u ∧ unitMonomial C.e a = u * unitMonomial e q) ∧
    (IsSncAt (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D) R' ↔
      ∃ (n : ℕ) (t : Fin n → Fin r → ℤ), Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsFreeModuloUnits R' Q e t)

def ToricChartOfSaturatedExtension : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (A : Subalgebra k K) (p : ℕ)
  {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (α β : Fin r → ℤ),
  p.Prime → ¬ IsUnit (p : k) → Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A → Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChart p A Q e α β →
  (∀ R ∈ spec A, IsUnitIn R (unitMonomial e α) → IsRegularLocalRing R) →
  ∀ (Q' : AddSubmonoid (Fin r → ℤ)) (q₀ : Fin r → ℤ), IsToric Q' → Q ≤ Q' → q₀ ∈ Q →
    (∀ a ∈ Q', ∃ b ∈ Q, ∃ s t : ℤ, a = b + s • α + t • q₀) → (∃ a ∈ Q', ∃ s : ℤ, -q₀ = a + s • α) →
    ∀ A' : Subalgebra k K, A' = Algebra.adjoin k ((A : Set K) ∪ {f | ∃ q ∈ Q', f = unitMonomial e q}) →
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A' ∧ normalization A' = A' ∧ Nonempty (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChart p A' Q' e α β) ∧
      ∀ R' ∈ spec A', IsUnitIn R' (unitMonomial e α) → IsRegularLocalRing R'

def IntegralClosureMonomialIdealOnChart : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (A : Subalgebra k K) (p : ℕ)
  {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (α β : Fin r → ℤ),
  p.Prime → ¬ IsUnit (p : k) → Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChart p A Q e α β → Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A →
  ∀ R ∈ spec A, unitMonomial e α ∈ nonUnitsIn R →
  ∀ E, IsMonoidIdeal Q E →
    idealIntegralClosure R (monomialSpanOfSet R e E) = monomialSpanOfSet R e {q | q ∈ Q ∧ ∀ lam : (Fin r → ℤ) →+ ℤ, (∀ a ∈ Q, 0 ≤ lam a) →
      (∀ a ∈ Q, IsUnitIn R (unitMonomial e a) → lam a = 0) → ∀ b, (∀ a ∈ E, b ≤ lam a) → b ≤ lam q}

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
