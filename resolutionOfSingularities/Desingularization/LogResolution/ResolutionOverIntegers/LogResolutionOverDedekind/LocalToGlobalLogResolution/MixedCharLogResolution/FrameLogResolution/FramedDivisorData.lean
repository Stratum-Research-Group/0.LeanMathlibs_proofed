import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.BlowupChartAdjoinSaturation
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ChartLogCoordinatesOfStratum
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.PowerSeriesBaseRingLogCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.PowerSeriesBaseRingFaceBasis
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.FramedDivisorCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.StarSubdivisionChart Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.DivisorChartStructure
open Desingularization.LogResolution.BirationalAlgebra.LogCharts (laurentMonomial)
universe u
variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

structure FramedDivisorData : Type (u + 1) where
  K : Type u
  [fld : Field K]
  [alg : Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K]
  F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0
  nD : ℕ
  D : Fin nD → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)

def IsDivisorChartWitness {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0) {m : ℕ}
    (D : Fin m → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)) (πb : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) (A : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K) {r : ℕ}
    (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (α a₀ : Fin r → ℤ) : Prop :=
  IsAdmissibleFrame p true F ∧ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDivisorData F D ∧ LiesOver (spec A) F.X ∧ πb = Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback F.X F.π) D ∧ Nonempty (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChart p A Q e α a₀) ∧
    Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsBoundaryCompatibleChart (pullback F.X F.π) D A e α a₀ ∧ (∀ R ∈ spec A, IsUnitIn R (unitMonomial e α) → Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsSncWithDivisors (pullback F.X F.π) D R) ∧
    Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasLogCoordinatesOnUnitLocus (pullback F.X F.π) D A Q e α

def divisorChartStructureAt (P : FramedDivisorData.{u} p) : EtaleChartStructure (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) :=
  ⟨fun {K} _ _ πb A {r _ _} e Q _ _ a₀ => ∃ (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0) (m : ℕ)
    (D : Fin m → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)) (α : Fin r → ℤ), (⟨K, F, m, D⟩ : FramedDivisorData.{u} p) = P ∧
    IsDivisorChartWitness p F D πb A e Q α a₀⟩

section
variable {p}
variable {K : Type u} [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] {πb : IdealSheaf (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K} {A : Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K}
  {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K} {W : Fin d → K} {a₀ : Fin r → ℤ}

theorem exists_isDivisorChartWitness_of_isEtaleChart {F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0} {nD : ℕ} {D : Fin nD → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)}
    (h : (divisorChartStructureAt p ⟨K, F, nD, D⟩).ok πb A e Q y W a₀) : ∃ α, IsDivisorChartWitness p F D πb A e Q α a₀ := by
  obtain ⟨F', m, D', α, hP, h⟩ := h
  cases hP
  exact ⟨α, h⟩

theorem isToricLogChart_divisorChartStructure_of_divisorChartStructureAt {P : FramedDivisorData.{u} p} (h : IsToricLogChart (divisorChartStructureAt p P) πb A e Q y W a₀) :
    IsToricLogChart (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.DivisorChartStructure.divisorChartStructure p) πb A e Q y W a₀ := by
  obtain ⟨h1, h2, h3, h4, ⟨F, m, D, α, -, h5⟩, h6, h7, h8, h9⟩ := h
  exact ⟨h1, h2, h3, h4, ⟨F, m, D, α, h5⟩, h6, h7, h8, h9⟩
end

variable (P : FramedDivisorData.{u} p)

theorem existsLogCoordOfLogChart_divisorChartStructureAt : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.ExistsLogCoordOfLogChart (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) (divisorChartStructureAt p P) :=
  fun K _ _ _ π A r c d e Q y W a₀ h => existsLogCoordOfLogChart_divisorChartStructure p K π A r c d e Q y W a₀ (isToricLogChart_divisorChartStructure_of_divisorChartStructureAt h)

theorem logChartComponentsAreFacets_divisorChartStructureAt : LogChartComponentsAreFacets (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) (divisorChartStructureAt p P) :=
  fun K _ _ _ π V A r c d e Q y W a₀ hV h => logChartComponentsAreFacets_divisorChartStructure p K π V A r c d e Q y W a₀ hV (isToricLogChart_divisorChartStructure_of_divisorChartStructureAt h)

theorem logChartFaceIsUnitFace_divisorChartStructureAt : LogChartFaceIsUnitFace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) (divisorChartStructureAt p P) :=
  fun K _ _ _ π A r c d e Q F y W a₀ h => logChartFaceIsUnitFace_divisorChartStructure p K π A r c d e Q F y W a₀ (isToricLogChart_divisorChartStructure_of_divisorChartStructureAt h)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.FramedDivisorCharts
