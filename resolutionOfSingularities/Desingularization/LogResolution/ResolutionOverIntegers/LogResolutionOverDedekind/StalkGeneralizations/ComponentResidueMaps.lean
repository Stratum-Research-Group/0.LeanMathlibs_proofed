import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.StalkGeneralizations.RelativeLogResolution
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.ResolutionAtPrimes
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.CohenRingData
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.BlowupChartAxioms.ToricExtensionProperties
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.DefiningForms
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.FiberSaturatedLogResolution

section
variable {k K KH : Type u} [CommRing k] [Field K] [Algebra k K] [Field KH] [Algebra k KH]

def IsResidueMap (O : Subalgebra k K) (ρ : O →ₐ[k] KH) : Prop :=
  Function.Surjective ρ ∧ ∀ x : O, ρ x = 0 ↔ ¬ IsUnitIn O (x : K)

def IsComponentFrame {j : ℕ} (F : EquivariantBoundaryVariety k K j) (W : PointSpace k K) (O : Subalgebra k K) (ρ : O →ₐ[k] KH)
    (FH : EquivariantBoundaryVariety k KH 0) : Prop :=
  FH.X = normalizedClosure W O ρ ∧ (∀ S ∈ FH.X, FH.π S = pullbackAlong W O ρ (pullback F.X F.π) S) ∧ FH.p = F.p

def ResidueCharUnitOnDivisors {j : ℕ} (F : EquivariantBoundaryVariety k K j) {m : ℕ} (D : Fin m → Set (Subalgebra k K)) : Prop :=
  ∀ R ∈ F.X, (1 : K) ∈ F.π R → ∀ i, ∀ O ∈ D i, R ≤ O → IsUnitIn R (F.p : K)

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.FiberSaturatedLogResolution
