import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.DivisorChartStructure
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ShrunkChartStrata
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ChartLogCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.DivisorChartStructure
open Desingularization.LogResolution.BirationalAlgebra.ToricFans (IsFacetFunctional)
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

def ChartLogCoordinatesAt (π : IdealSheaf k K) {m : ℕ} (D : Fin m → Set (Subalgebra k K)) (R : Subalgebra k K) {r : ℕ}
    (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) : Prop :=
  ∃ C : LogCoordinates R (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D R), (∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i) ∧
    ∃ (t : Fin C.r → Fin r → ℤ) (φ : Fin C.r → ((Fin r → ℤ) →+ ℤ)), (∀ i, t i ∈ Q) ∧
      (∀ i, IsFacetFunctional (Q : Set (Fin r → ℤ)) (φ i)) ∧ (∀ i, ∀ q ∈ Q, IsUnitIn R (unitMonomial e q) → φ i q = 0) ∧
      (∀ i j, φ i (t j) = if i = j then 1 else 0) ∧
      (∀ a ∈ Q, ∃ (c : Fin C.r → ℕ) (f₁ f₂ : Fin r → ℤ), f₁ ∈ Q ∧ f₂ ∈ Q ∧ IsUnitIn R (unitMonomial e f₁) ∧
        IsUnitIn R (unitMonomial e f₂) ∧ a + f₂ = f₁ + ∑ i, c i • t i) ∧
      (∀ i, IsUnitIn R ((C.e i : K) / unitMonomial e (t i))) ∧
      (∀ i, ∃ j, ∃ O ∈ D j, R ≤ O ∧ unitMonomial e (t i) ∈ nonUnitsIn O ∧ ∀ i', i' ≠ i → IsUnitIn O (unitMonomial e (t i'))) ∧
      ∀ j, ∀ O ∈ D j, R ≤ O → ∃ i, unitMonomial e (t i) ∈ nonUnitsIn O

theorem hasLogCoordinatesOnUnitLocus_iff (π : IdealSheaf k K) {m : ℕ} (D : Fin m → Set (Subalgebra k K)) (A : Subalgebra k K) {r : ℕ}
    (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (α : Fin r → ℤ) :
    Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasLogCoordinatesOnUnitLocus π D A Q e α ↔ ∀ R ∈ spec A, IsUnitIn R (unitMonomial e α) → ChartLogCoordinatesAt π D R Q e := Iff.rfl

end

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

def ChartLogCoordinatesAtGeneralizations : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0) {nD : ℕ}
    (D : Fin nD → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)) (V : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K), IsGoodChartSpace p F D V →
  ∀ (A : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (α β : Fin r → ℤ),
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A → spec A ⊆ V → Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChart p A Q e α β → Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsBoundaryCompatibleChart (pullback F.X F.π) D A e α β →
    ∀ R ∈ spec A, unitMonomial e α ∈ nonUnitsIn R → Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.IsCentredShrunk R A Q e →
    ∀ u ∈ spec A, R ≤ u → IsUnitIn u (unitMonomial e α) → ChartLogCoordinatesAt (pullback F.X F.π) D u Q e

def ChartLogCoordinatesOfStratum : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0) {nD : ℕ}
    (D : Fin nD → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)) (V : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K), IsGoodChartSpace p F D V →
  ∀ (A : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (α β : Fin r → ℤ),
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A → spec A ⊆ V → Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChart p A Q e α β → Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsBoundaryCompatibleChart (pullback F.X F.π) D A e α β →
    ∀ u ∈ spec A, IsUnitIn u (unitMonomial e α) → ∃ ρ ∈ strata V (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D), u ≤ ρ ∧
      (ChartLogCoordinatesAt (pullback F.X F.π) D ρ Q e → ChartLogCoordinatesAt (pullback F.X F.π) D u Q e)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ChartLogCoordinates
