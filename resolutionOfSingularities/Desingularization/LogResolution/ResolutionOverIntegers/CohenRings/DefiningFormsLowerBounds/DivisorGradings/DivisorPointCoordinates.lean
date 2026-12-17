import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.SpanInNonUnits
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.TorusCoordinates
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.DominatingLocalSubalgebra end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.DominatingLocalSubalgebra
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueToTorsorField
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.DominatingLocalSubalgebra
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueToTorsorField.torsorCoordinates_last (D : DivisorConstructionData Λ p e t) : D.torusCoordinates (Fin.last D.j) = D.Tp := by
  simp [DivisorConstructionData.torusCoordinates]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueToTorsorField.torsorCoordinates_castSucc (D : DivisorConstructionData Λ p e t) (i : Fin D.j) : D.torusCoordinates i.castSucc = algebraMap D.H.K D.Hp.K (D.ym.T i) := by
  simp [DivisorConstructionData.torusCoordinates]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueToTorsorField.algebraMap_mem_fiberPoint (D : DivisorConstructionData Λ p e t) (P : DivisorPointData D) {x : D.H.K} (hx : x ∈ D.xm.η) : algebraMap D.H.K D.Hp.K x ∈ P.ξ := by
  rw [← P.ξover] at hx
  exact hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueToTorsorField.isUnitIn_torusCoordinate_genericPoint (D : DivisorConstructionData Λ p e t) (i : Fin D.j) : IsUnitIn D.xm.η (D.ym.T i) := by
  obtain ⟨hT, hπ⟩ := D.levelHypotheses.2.2.2.2.2.2.1 D.xm.η D.xm.mem i
  have h1 := D.xm.off
  rw [hπ] at h1
  have h1' : (1 : D.H.K) ∈ Submodule.span D.xm.η {D.ym.T i ^ D.S.radiusExponent} := h1
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h1'
  have hne := D.ym.Tne i
  refine ⟨hT, hne, ?_⟩
  have hr : D.S.radiusExponent = 4 * (D.S.N + m + e + 2) + 1 := rfl
  have ha' : (a : D.H.K) * D.ym.T i ^ D.S.radiusExponent = 1 := ha
  have hinv : (D.ym.T i)⁻¹ = (a : D.H.K) * D.ym.T i ^ (4 * (D.S.N + m + e + 2)) := by
    rw [hr, pow_succ] at ha'
    exact (eq_inv_of_mul_eq_one_left (by rw [mul_assoc]; exact ha')).symm
  rw [hinv]
  exact D.xm.η.mul_mem a.2 (D.xm.η.pow_mem hT _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueToTorsorField.isUnitIn_fiberPoint_torsorCoordinates (D : DivisorConstructionData Λ p e t) (P : DivisorPointData D) (i : Fin (D.j + 1)) : IsUnitIn P.ξ (D.torusCoordinates i) := by
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [torsorCoordinates_last]
    exact P.ξT
  · rw [torsorCoordinates_castSucc]
    obtain ⟨h1, h2, h3⟩ := isUnitIn_torusCoordinate_genericPoint D i
    refine ⟨algebraMap_mem_fiberPoint D P h1, by simpa using h2, ?_⟩
    rw [← map_inv₀]
    exact algebraMap_mem_fiberPoint D P h3

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueToTorsorField.isUnitIn_divisorPoint_torsorCoordinates (D : DivisorConstructionData Λ p e t) (P : DivisorPointData D) (i : Fin (D.j + 1)) : IsUnitIn P.η (D.torusCoordinates i) :=
  isUnitIn_of_le P.ξη (isUnitIn_fiberPoint_torsorCoordinates D P i)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueToTorsorField.torsorCoordinates_mem_piece (D : DivisorConstructionData Λ p e t) (i : Fin (D.j + 1)) : D.torusCoordinates i ∈ D.Hp.F.G.pc (Pi.single i 1) := by
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [torsorCoordinates_last, ← snoc_zero_one]
    exact D.isRadiusTorsorFrame.2.2.2.2.2.2.1
  · rw [torsorCoordinates_castSucc, ← snoc_single_castSucc]
    exact D.isRadiusTorsorFrame.2.2.2.2.2.1 _ _ (D.ym.Thom i)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueToTorsorField.residue_mem_piece {D : DivisorConstructionData Λ p e t} (P : DivisorPointData D) {l} {x : D.Hp.K} (hx : x ∈ P.η) (hl : x ∈ D.Hp.F.G.pc l) :
    P.ρ ⟨x, hx⟩ ∈ P.gradingPiece l :=
  ⟨⟨x, hx⟩, hl, rfl⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueToTorsorField

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueToTorsorField Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.DominatingLocalSubalgebra
universe u
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.divisorConstructionData_compatible_embeddedPointData : DivisorCoordinatesAreHomogeneous Λ p κ red s t φ := by
  intro _ D P
  refine ⟨fun i h => ?_, fun i => ?_, fun x => ?_⟩
  · exact ((P.ker _).1 h) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueToTorsorField.isUnitIn_divisorPoint_torsorCoordinates D P i)
  · exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueToTorsorField.residue_mem_piece P _ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueToTorsorField.torsorCoordinates_mem_piece D i)
  · obtain ⟨h, hx⟩ := P.ρYeq x
    rw [hx, ← snoc_zero_zero]
    apply Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.ResidueToTorsorField.residue_mem_piece P h
    exact D.isRadiusTorsorFrame.2.2.2.2.2.1 _ _ (D.ym.deg0 _)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
