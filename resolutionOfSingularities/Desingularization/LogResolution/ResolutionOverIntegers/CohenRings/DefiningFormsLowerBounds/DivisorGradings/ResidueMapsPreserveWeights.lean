import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ResidueComposites
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.FiberResidueMap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BlowupModelOfRadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.TowerResidueMapPieces
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.TowerResidueMapCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.ExtendedPiece
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.ResidueMapWeights
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.TorusGradingExtension end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.TorusGradingExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TowerResidueMap
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.TorusGradingExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Polynomial
universe u

variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ} [IsNoetherianRing Λ] {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorConstructionData Λ p e t} (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorPointData D)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TowerResidueMap.torsorCoordinate_ne_zero : D.Tp ≠ 0 := by
  intro h0
  apply D.isRadiusTorsorFrame.1
  rw [h0]
  exact isAlgebraic_zero

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TowerResidueMap.fiberResidueMap_torsorCoordinate : P.fiberResidueMap ⟨D.Tp, P.ξT.1⟩ = D.XT.T D.j := by
  obtain ⟨h5, e5⟩ := P.agreeT (Fin.last D.j)
  have hl : D.XT.torusCoordinates (D.j + 1) (Fin.last D.j) = D.XT.T D.j := by simp [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BlowupTorsorTower.torusCoordinates]
  rw [← hl, ← e5, FiberResidueMap.fiberResidueMap_apply]
  congr 1; apply Subtype.ext; simp only; congr 1; apply Subtype.ext
  simp [DivisorConstructionData.torusCoordinates]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TowerResidueMap.fiberResidueMap_mem_piece (L : Fin (D.j + 1) → ℤ) (x : P.ξ) (hx : (x : D.Hp.K) ∈ D.Hp.F.G.pc L) :
    P.fiberResidueMap x ∈ (D.XT.FX (D.j + 1)).G.pc L := by
  have tr := D.isRadiusTorsorFrame
  obtain ⟨h, hh, hxe⟩ := exists_eq_algebraMap_mul_pow_of_mem_piece D.H.F.G D.Hp.F.G D.Tp tr.2.2.2.2.2.1 tr.2.2.2.2.2.2.1 (torsorCoordinate_ne_zero) tr.2.1 hx
  set c := L (Fin.last D.j)
  obtain ⟨hc, ec⟩ := map_zpow_of_isUnitIn P.fiberResidueMap P.ξT c
  obtain ⟨hc', -⟩ := map_zpow_of_isUnitIn P.fiberResidueMap P.ξT (-c)
  have hξ : algebraMap D.H.K D.Hp.K h ∈ P.ξ := by
    have : algebraMap D.H.K D.Hp.K h = (x : D.Hp.K) * D.Tp ^ (-c) := by
      rw [hxe, mul_assoc, ← zpow_add₀ torsorCoordinate_ne_zero, add_neg_cancel, zpow_zero, mul_one]
    rw [this]
    exact P.ξ.mul_mem x.2 hc'
  have hη : h ∈ D.xm.η := by
    rw [← P.ξover]
    exact hξ
  have hsplit : x = ⟨_, hξ⟩ * ⟨_, hc⟩ := Subtype.ext hxe
  rw [hsplit, map_mul, ec, fiberResidueMap_torsorCoordinate]
  have e1 : P.fiberResidueMap ⟨_, hξ⟩ = algebraMap (D.XT.KT D.j) (D.XT.KT (D.j + 1)) (D.xm.ρ ⟨h, hη⟩) :=
    residueComposites_eq P ⟨h, hη⟩
  rw [e1]
  have w1 := towerResidueMap_mem_piece D (Fin.init L) ⟨h, hη⟩ hh
  have w2 := (D.XT.isRadiusTorsorFrame D.j).2.2.2.2.2.1 _ _ w1
  have w3 := zpow_mem_piece _ (D.XT.isRadiusTorsorFrame D.j).2.2.2.2.2.2.1 c
  have := (D.XT.FX (D.j + 1)).G.mul _ _ _ _ w2 w3
  rwa [snoc_init_add_smul_snoc_eq] at this

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TowerResidueMap

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.residueMapsPreserveWeights (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) : ResidueMapsPreserveWeights Λ p κ red s t φ :=
  fun hW D P => haveI := hW.isNoetherianRing_of_frobeniusLiftBase; ⟨TowerResidueMap.towerResidueMap_mem_piece D, TowerResidueMap.fiberResidueMap_mem_piece P⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
