import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.FacetsOfRegularSncChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.BirationalAlgebra.ToricFans Desingularization.CommutativeAlgebraAndCones.RationalCones Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ConvexFaceDuality

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ToricChartComponents

def QuotientByFaceIsFree (k : Type u) [CommRing k] : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (π : IdealSheaf k K) {m : ℕ}
  (D : Fin m → Set (Subalgebra k K)) (V : PointSpace k K) (A : Subalgebra k K) (p : ℕ) {r : ℕ}
  (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (α β : Fin r → ℤ),
  p.Prime → ¬ IsUnit (p : k) → IsNormalVariety V → spec A ⊆ V → Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChart p A Q e α β →
  Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsBoundaryCompatibleChart π D A e α β → (∀ R ∈ spec A, IsUnitIn R (unitMonomial e α) → Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors π D R) →
  ∀ R ∈ spec A, unitMonomial e α ∈ nonUnitsIn R → Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.IsCentredShrunk R A Q e →
  ∀ u ∈ spec A, R ≤ u → IsUnitIn u (unitMonomial e α) →
    ∃ (n : ℕ) (t : Fin n → Fin r → ℤ) (φ : Fin n → ((Fin r → ℤ) →+ ℤ)), (∀ i, t i ∈ Q) ∧
      (∀ i, IsFacetFunctional (Q : Set (Fin r → ℤ)) (φ i)) ∧ (∀ i, ∀ q ∈ Q, IsUnitIn u (unitMonomial e q) → φ i q = 0) ∧
      (∀ i j, φ i (t j) = if i = j then 1 else 0) ∧
      ∀ a ∈ Q, ∃ (c : Fin n → ℕ) (f₁ f₂ : Fin r → ℤ), f₁ ∈ Q ∧ f₂ ∈ Q ∧ IsUnitIn u (unitMonomial e f₁) ∧
        IsUnitIn u (unitMonomial e f₂) ∧ a + f₂ = f₁ + ∑ i, c i • t i

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ToricChartComponents
