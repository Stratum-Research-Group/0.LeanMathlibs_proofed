import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LogPrincipalizationDefs
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RationalPowerIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.CohenRingData
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.LogRegularDivisors
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.BlowupChartAxioms.ToricExtensionProperties
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.FiberSaturatedLogResolution

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

def TubeIsNeighborhood {j : ℕ} (F : EquivariantBoundaryVariety k K j) (V : PointSpace k K) (C : Set (LocalSeminorm k K)) : Prop :=
  C ⊆ F.normSphere ∧ ∃ O : Set (LocalSeminorm k K), @IsOpen _ F.topology O ∧ C ⊆ O ∧ O ∩ F.normSphere ⊆ F.tube V

def IsSncNeighborhood {j : ℕ} (F : EquivariantBoundaryVariety k K j) {m : ℕ} (D : Fin m → Set (Subalgebra k K)) (C : Set (LocalSeminorm k K))
    (Ws Vs : PointSpace k K) : Prop :=
  F.IsBlowupModel Ws ∧ IsOpenSubspace Vs Ws ∧
    (∀ R ∈ Vs, (1 : K) ∉ pullback F.X F.π R → Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors (pullback F.X F.π) D R) ∧
    (∀ R ∈ Vs, IsPrincipalAt (pullback F.X F.π) R) ∧ TubeIsNeighborhood F Vs C

def sublevelSet {j : ℕ} (F : EquivariantBoundaryVariety k K j) (a b : IdealSheaf k K) (x : ℝ) : Set (LocalSeminorm k K) :=
  {w | w ∈ F.normSphere ∧ idealNorm F.X a w ≤ x * idealNorm F.X b w}

end

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CohenRingData.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.baseRing p))]

def IsStandardFrame (flat : Bool) {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.baseRing.{u} p) K] (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.baseRing.{u} p) K 0) : Prop :=
  F.p = p ∧ IsQuasiProjective F.X ∧ (flat = true → Function.Injective (algebraMap (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.baseRing.{u} p) K)) ∧
    (flat = false → ((p : ℕ) : K) = 0)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.FiberSaturatedLogResolution
