import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BlowupModelOfRadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.TowerResidueMapCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.TowerResidueMapPieces
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.FiberResidueMap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BoundaryVarietyDefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.NormClosureStrictTransform
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.HomogeneousDecompositionNonUnits
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalVarieties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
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

variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ} [IsNoetherianRing Λ] {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorConstructionData Λ p e t} (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorPointData D)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TowerResidueMap.algebraMap_mem_fiberPoint {h : D.H.K} (hh : h ∈ D.xm.η) : algebraMap D.H.K D.Hp.K h ∈ P.ξ := by
  rw [← P.ξover] at hh
  exact hh

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TowerResidueMap.mapViaTorsorResidue : D.xm.η →ₐ[Λ] D.XT.KT (D.j + 1) :=
  P.fiberResidueMap.comp (((IsScalarTower.toAlgHom Λ D.H.K D.Hp.K).comp D.xm.η.val).codRestrict P.ξ
    (fun x => algebraMap_mem_fiberPoint P x.2))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TowerResidueMap.mapViaLevelResidue : D.xm.η →ₐ[Λ] D.XT.KT (D.j + 1) :=
  (IsScalarTower.toAlgHom Λ (D.XT.KT D.j) (D.XT.KT (D.j + 1))).comp D.xm.ρ

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TowerResidueMap.fiberComposite_apply (x : D.xm.η) : mapViaTorsorResidue P x = P.fiberResidueMap ⟨_, algebraMap_mem_fiberPoint P x.2⟩ := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TowerResidueMap.residueComposites_eq_of_mem_base {y : D.S.KY} (hye : y ∈ D.S.e.η) (hy : y ∈ D.ym.η) (h : D.ym.ρ ⟨y, hy⟩ ∈ D.xm.η) :
    mapViaTorsorResidue P ⟨_, h⟩ = (mapViaLevelResidue (D := D)) ⟨_, h⟩ := by
  obtain ⟨hx, hy2, e2⟩ := P.agreeX ⟨y, hye⟩
  obtain ⟨h3, e3⟩ := P.ρYeq ⟨y, hx⟩
  obtain ⟨h4, h5, e4⟩ := exists_towerResidueMap_eq_tower_inclusion D ⟨y, hye⟩
  have r2 : (mapViaLevelResidue (D := D)) ⟨_, h⟩ = D.XT.toLevelField (D.j + 1) (D.S.e.ρ ⟨y, hye⟩) := by
    simp only [mapViaLevelResidue, AlgHom.comp_apply]
    rw [show D.xm.ρ ⟨_, h⟩ = D.XT.toLevelField D.j (D.S.e.ρ ⟨y, hye⟩) from e4]
    rfl
  rw [r2, ← e2, fiberComposite_apply, FiberResidueMap.fiberResidueMap_apply]
  congr 1
  apply Subtype.ext
  exact e3.symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TowerResidueMap.torusCoordinates_castSucc (i : Fin D.j) : D.torusCoordinates i.castSucc = algebraMap D.H.K D.Hp.K (D.ym.T i) := by
  simp [DivisorConstructionData.torusCoordinates]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TowerResidueMap.tower_torusCoordinates_castSucc (i : Fin D.j) :
    D.XT.torusCoordinates (D.j + 1) i.castSucc = algebraMap (D.XT.KT D.j) (D.XT.KT (D.j + 1)) (D.XT.torusCoordinates D.j i) := by
  simp [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BlowupTorsorTower.torusCoordinates]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TowerResidueMap.residueComposites_eq_coordinate (i : Fin D.j) (h : D.ym.T i ∈ D.xm.η) : mapViaTorsorResidue P ⟨_, h⟩ = (mapViaLevelResidue (D := D)) ⟨_, h⟩ := by
  obtain ⟨h5, e5⟩ := P.agreeT i.castSucc
  have r2 : (mapViaLevelResidue (D := D)) ⟨_, h⟩ = algebraMap (D.XT.KT D.j) (D.XT.KT (D.j + 1)) (D.XT.torusCoordinates D.j i) := by
    simp only [mapViaLevelResidue, AlgHom.comp_apply]
    rw [towerResidueMap_coordinate_eq_torusCoordinates D i]
    rfl
  rw [r2, ← tower_torusCoordinates_castSucc, ← e5, fiberComposite_apply, FiberResidueMap.fiberResidueMap_apply]
  congr 1
  apply Subtype.ext
  simp only
  congr 1
  apply Subtype.ext
  exact (torusCoordinates_castSucc i).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TowerResidueMap.residueComposites_eq (x : D.xm.η) : mapViaTorsorResidue P x = (mapViaLevelResidue (D := D)) x := by
  obtain ⟨RY, hRY, hRYle, hloc⟩ := D.ym.imm D.xm.η D.xm.mem D.xm.off
  have hR : ∀ y ∈ RY, ∃ hy : y ∈ D.ym.η, D.ym.ρ ⟨y, hy⟩ ∈ D.xm.η := fun y hy =>
    ⟨hRYle hy, hloc.1 (Algebra.subset_adjoin (Or.inl (Or.inl ⟨⟨y, hRYle hy⟩, hy, rfl⟩)))⟩
  have hle := le_pointData_genericPoint_of_residueMap_mem D hRY hR
  set E : Subalgebra Λ D.H.K := (AlgHom.equalizer (mapViaTorsorResidue P) ((mapViaLevelResidue (D := D)))).map D.xm.η.val with hE
  have memE : ∀ z (hz : z ∈ D.xm.η), mapViaTorsorResidue P ⟨z, hz⟩ = (mapViaLevelResidue (D := D)) ⟨z, hz⟩ → z ∈ E :=
    fun z hz e => ⟨⟨z, hz⟩, e, rfl⟩
  have hadj := Algebra.adjoin_le (R := Λ) (S := E) (s := {z | ∃ y : D.ym.η, (y : D.S.KY) ∈ RY ∧ z = D.ym.ρ y} ∪
      Set.range D.ym.T ∪ Set.range (fun i => (D.ym.T i)⁻¹)) (by
    rintro z ((⟨y, hy, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · obtain ⟨h1, h2⟩ := hR y hy
      exact memE _ h2 (residueComposites_eq_of_mem_base P (hle hy) h1 h2)
    · exact memE _ (isUnitIn_towerGenericPoint_coordinate D i).1 (residueComposites_eq_coordinate P i _)
    · have hu := isUnitIn_towerGenericPoint_coordinate D i
      refine memE _ hu.2.2 ?_
      have i1 := map_inv_of_isUnitIn (mapViaTorsorResidue P) hu
      have i2 := map_inv_of_isUnitIn ((mapViaLevelResidue (D := D))) hu
      rw [i1, i2, residueComposites_eq_coordinate P i])
  obtain ⟨a, ha, b, hb, hbu, hxab⟩ := hloc.2 x x.2
  obtain ⟨za, hza, eza⟩ := hadj ha
  obtain ⟨zb, hzb, ezb⟩ := hadj hb
  have hmul : x * zb = za := by
    apply Subtype.ext
    show (x : D.H.K) * zb = za
    rw [show (zb : D.H.K) = b from ezb, show (za : D.H.K) = a from eza, hxab]
    field_simp [hbu.2.1]
  have hne : (mapViaLevelResidue (D := D)) zb ≠ 0 := by
    have : zb = ⟨b, hbu.1⟩ := Subtype.ext ezb
    rw [this]
    simp only [mapViaLevelResidue, AlgHom.comp_apply]
    intro h0
    have h0' : D.xm.ρ ⟨b, hbu.1⟩ = 0 := by
      simpa using h0
    exact (D.xm.ker _).1 h0' hbu
  have h1 := congrArg (mapViaTorsorResidue P) hmul
  have h2 := congrArg ((mapViaLevelResidue (D := D))) hmul
  rw [map_mul] at h1 h2
  have hza' : mapViaTorsorResidue P za = (mapViaLevelResidue (D := D)) za := hza
  have hzb' : mapViaTorsorResidue P zb = (mapViaLevelResidue (D := D)) zb := hzb
  rw [hza', hzb'] at h1
  exact mul_right_cancel₀ hne (h1.trans h2.symm)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TowerResidueMap
