import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LogPrincipalizationDefs
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RationalPowerIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.LogRegularDivisors
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

def IsTubeNeighborhood {j : ℕ} (F : EquivariantBoundaryVariety k K j) (V : PointSpace k K) (C : Set (LocalSeminorm k K)) : Prop :=
  C ⊆ F.normSphere ∧ ∃ O : Set (LocalSeminorm k K), @IsOpen _ F.topology O ∧ C ⊆ O ∧ O ∩ F.normSphere ⊆ F.tube V

def IsSncStructureNear {j : ℕ} (F : EquivariantBoundaryVariety k K j) {m : ℕ} (D : Fin m → Set (Subalgebra k K)) (C : Set (LocalSeminorm k K))
    (Ws Vs : PointSpace k K) : Prop :=
  F.IsBlowupModel Ws ∧ IsOpenSubspace Vs Ws ∧ (∀ R ∈ Vs, (1 : K) ∉ pullback F.X F.π R → IsSncWithDivisors (pullback F.X F.π) D R) ∧
    (∀ R ∈ Vs, IsPrincipalAt (pullback F.X F.π) R) ∧ IsTubeNeighborhood F Vs C

def ExtendsSncStructureNear {j : ℕ} (F : EquivariantBoundaryVariety k K j) {m : ℕ} (D : Fin m → Set (Subalgebra k K)) (W Vs : PointSpace k K)
    (C : Set (LocalSeminorm k K)) : Prop :=
  ∃ Vs' V₀ : PointSpace k K, Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsLogBlowup (pullback F.X F.π) D Vs Vs' ∧ IsOpenSubspace V₀ Vs' ∧ IsOpenSubspace V₀ W ∧ IsTubeNeighborhood F V₀ C

def sublevelSet {j : ℕ} (F : EquivariantBoundaryVariety k K j) (a b : IdealSheaf k K) (x : ℝ) : Set (LocalSeminorm k K) :=
  {w | w ∈ F.normSphere ∧ idealNorm F.X a w ≤ x * idealNorm F.X b w}

end

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

def IsAdmissibleFrame (flat : Bool) {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0) : Prop :=
  F.p = p ∧ IsQuasiProjective F.X ∧ (flat = true → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F p.parameters) ∧
    (flat = false → ((p : ℕ) : K) = 0)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
