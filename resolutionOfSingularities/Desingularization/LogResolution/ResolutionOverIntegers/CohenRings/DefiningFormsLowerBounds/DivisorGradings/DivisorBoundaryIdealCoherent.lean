import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BaseDatum
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NextFrameWithOrder
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorQuasiProjective
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ClosureFiniteSum end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ClosureFiniteSum
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorFrameQuasiProjectivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorFrameQuasiProjectivity

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorFrameQuasiProjectivity
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ClosureFiniteSum
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
universe u

variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorFrameQuasiProjectivity.torusCoordinates_last (D : DivisorConstructionData.{u} Λ p e t) : D.torusCoordinates (Fin.last D.j) = D.Tp := by
  simp [DivisorConstructionData.torusCoordinates]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorFrameQuasiProjectivity.torusCoordinate_last_ne_zero {D : DivisorConstructionData.{u} Λ p e t} (P : DivisorPointData D) : P.torusCoordinate (Fin.last D.j) ≠ 0 := by
  intro h
  have hU : IsUnitIn P.η (D.torusCoordinates (Fin.last D.j)) := by
    rw [torusCoordinates_last]
    obtain ⟨h1, h2, h3⟩ := P.ξT
    exact ⟨P.ξη h1, h2, P.ξη h3⟩
  exact ((P.ker _).1 h) hU

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorFrameQuasiProjectivity.residueChar_mem_boundaryIdeal {D : DivisorConstructionData.{u} Λ p e t} (P : DivisorPointData D) {R : Subalgebra Λ P.K'} (hR : R ∈ P.divisorSpace) :
    ((D.Hp.F.p : ℕ) : P.K') ∈ P.boundaryIdeal R := by
  obtain ⟨R0, hR0, hle, rfl, -⟩ := hR
  obtain ⟨R1, hR1, -, -, -, -, -, -, hd⟩ := id hR0
  have hpη : ((D.Hp.F.p : ℕ) : D.Hp.K) ∈ P.η := natCast_mem P.η _
  have he : (⟨_, hpη⟩ : P.η) = ((D.Hp.F.p : ℕ) : P.η) := Subtype.ext (by simp)
  apply Submodule.subset_span
  refine ⟨⟨_, hpη⟩, R0, hR0, hle, ?_, ?_, ?_⟩
  · exact Submodule.subset_span ⟨R1, hR1, hd, D.Hp.F.pπ R1 hR1⟩
  · intro y hy
    exact ⟨y, hy, rfl⟩
  · rw [he, map_natCast]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorFrameQuasiProjectivity

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ClosureFiniteSum Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorFrameQuasiProjectivity
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.divisorBoundaryIdealIsCoherent_of_torusCoordinatePowEq (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) (hT : DivisorTorusCoordinatePowEqBoundary Λ p κ red s t φ) : DivisorBoundaryIdealIsCoherent Λ p κ red s t φ := by
  intro hM
  haveI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.HasBaseDatum.of_frobeniusLiftBase hM
  haveI := hM.isDomain
  haveI := hM.isNoetherianRing_of_frobeniusLiftBase
  haveI := hM.charZero
  intro D P
  refine ⟨fun A _ hAX => ?_, fun R hR => residueChar_mem_boundaryIdeal P hR⟩
  refine ⟨{P.torusCoordinate (Fin.last D.j) ^ D.S.radiusExponent}, Set.finite_singleton _, ?_, ⟨_, rfl, pow_ne_zero _ (torusCoordinate_last_ne_zero P)⟩,
    fun R hR => (hT hM D P R (hAX hR) (Fin.last D.j)).2⟩
  rw [Set.singleton_subset_iff]
  exact A.pow_mem ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.BaseDatum.chartAxioms Λ).mem_local.2 fun R hR => (hT hM D P R (hAX hR) _).1) _

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
