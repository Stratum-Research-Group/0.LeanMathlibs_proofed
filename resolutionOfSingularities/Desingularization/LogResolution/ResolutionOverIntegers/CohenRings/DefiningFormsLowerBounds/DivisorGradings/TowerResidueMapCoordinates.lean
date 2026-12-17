import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BlowupModelOfRadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.CompositeValuationRing
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.TorsorResidueCoordinates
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
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
universe u

variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ}

section
variable {S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData Λ p e t} (XT : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BlowupTorsorTower S)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TowerResidueMap.tower_inclusion_mem_piece_zero : ∀ (i : ℕ) (x : S.K), XT.toLevelField i x ∈ (XT.FX i).G.pc 0
  | 0, x => mem_piece_zero_of_rank_zero _ _
  | i + 1, x => by
    have h := (XT.isRadiusTorsorFrame i).2.2.2.2.2.1 0 _ (tower_inclusion_mem_piece_zero i x)
    rw [snoc_zero_zero] at h
    simpa [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BlowupTorsorTower.toLevelField] using h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TowerResidueMap.torusCoordinates_mem_piece_single : ∀ (i : ℕ) (a : Fin i), XT.torusCoordinates i a ∈ (XT.FX i).G.pc (Pi.single a 1)
  | 0, a => a.elim0
  | i + 1, a => by
    simp only [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BlowupTorsorTower.torusCoordinates]
    split_ifs with h
    · have h1 := (XT.isRadiusTorsorFrame i).2.2.2.2.2.1 _ _ (torusCoordinates_mem_piece_single i ⟨a.val, h⟩)
      rw [snoc_single_zero_eq_single_castSucc] at h1
      have : (⟨a.val, h⟩ : Fin i).castSucc = a := Fin.ext rfl
      rwa [this] at h1
    · have h1 := (XT.isRadiusTorsorFrame i).2.2.2.2.2.2.1
      rw [snoc_zero_one_eq_single_last] at h1
      have : a = Fin.last i := Fin.ext (by have := a.2; simp at h ⊢; omega)
      rwa [this]

end

section
variable [IsNoetherianRing Λ] (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorConstructionData Λ p e t)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TowerResidueMap.exists_towerResidueMap_eq_tower_inclusion : ∀ x : D.S.e.η, ∃ hx : (x : D.S.KY) ∈ D.ym.η, ∃ hy : D.ym.ρ ⟨x, hx⟩ ∈ D.xm.η,
    D.xm.ρ ⟨_, hy⟩ = D.XT.toLevelField D.j (D.S.e.ρ x) := D.levelHypotheses.2.2.2.2.2.2.2.1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TowerResidueMap.exists_towerResidueMap_coordinate_eq_torusCoordinates : ∀ i, ∃ h : D.ym.T i ∈ D.xm.η, D.xm.ρ ⟨_, h⟩ = D.XT.torusCoordinates D.j i :=
  D.levelHypotheses.2.2.2.2.2.2.2.2.1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TowerResidueMap.mem_and_boundaryIdeal_eq_spanIn_coordinate_pow : ∀ R ∈ D.H.F.X, ∀ i, D.ym.T i ∈ R ∧ D.H.F.π R = spanIn R {D.ym.T i ^ D.S.radiusExponent} :=
  D.levelHypotheses.2.2.2.2.2.2.1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TowerResidueMap.le_pointData_genericPoint_of_residueMap_mem {RY : Subalgebra Λ D.S.KY} (hRY : RY ∈ D.S.FY.X)
    (hR : ∀ x ∈ RY, ∃ hx : x ∈ D.ym.η, D.ym.ρ ⟨x, hx⟩ ∈ D.xm.η) : RY ≤ D.S.e.η := by
  refine le_of_forall_mem_compositeValuationRing D.ym.ρ D.xm.ρ D.ym.ker D.xm.ker (chartAxioms_of_isNoetherianRing Λ) D.S.FY.var D.S.e.mem hRY ?_ hR
  intro x hx
  obtain ⟨h1, h2, h3⟩ := exists_towerResidueMap_eq_tower_inclusion D ⟨x, hx⟩
  refine ⟨h1, h2, fun hn => ?_⟩
  rw [h3, (D.S.e.ker ⟨x, hx⟩).2 hn, map_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TowerResidueMap.towerResidueMap_mem_piece_zero {y : D.S.KY} (hy : y ∈ D.S.e.η) (h1 : y ∈ D.ym.η) (h2 : D.ym.ρ ⟨y, h1⟩ ∈ D.xm.η) :
    D.xm.ρ ⟨_, h2⟩ ∈ (D.XT.FX D.j).G.pc 0 := by
  obtain ⟨h1', h2', h3⟩ := exists_towerResidueMap_eq_tower_inclusion D ⟨y, hy⟩
  have : D.xm.ρ ⟨_, h2⟩ = D.XT.toLevelField D.j (D.S.e.ρ ⟨y, hy⟩) := h3
  rw [this]
  exact tower_inclusion_mem_piece_zero D.XT _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TowerResidueMap.boundaryExponent_pos : 0 < D.S.radiusExponent := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData.radiusExponent
  omega

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TowerResidueMap.isUnitIn_towerGenericPoint_coordinate (i : Fin D.j) : IsUnitIn D.xm.η (D.ym.T i) := by
  obtain ⟨hT, hπ⟩ := mem_and_boundaryIdeal_eq_spanIn_coordinate_pow D _ D.xm.mem i
  have h1 := D.xm.off
  rw [hπ] at h1
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h1
  have hc' : (c : D.H.K) * D.ym.T i ^ D.S.radiusExponent = 1 := hc
  have hne : D.ym.T i ≠ 0 := by
    intro h0
    rw [h0, zero_pow (boundaryExponent_pos D).ne', mul_zero] at hc'
    exact zero_ne_one hc'
  refine ⟨hT, hne, ?_⟩
  have : (c : D.H.K) * D.ym.T i ^ (D.S.radiusExponent - 1) = (D.ym.T i)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (boundaryExponent_pos D)]
    exact hc'
  rw [← this]
  exact D.xm.η.mul_mem c.2 (D.xm.η.pow_mem hT _)

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TowerResidueMap
