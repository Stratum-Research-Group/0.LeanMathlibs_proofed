import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BaseDatum
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GeneratorLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GenericTorsorPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NextFrameWithOrder
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GeneratorLocalizationMemSpace
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.TorsorPointUnits
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LocalizationAtGenerator end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LocalizationAtGenerator
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.LocalizationAtGenerator
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Submodule
universe u
variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ} {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorConstructionData Λ p e t} (X : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension.GenericTorsorPoint D)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension.algebraMap_mem_point {y : D.H.K} (hy : y ∈ D.xm.η) : algebraMap D.H.K D.Hp.K y ∈ X.ξ := by
  rw [← X.ξover] at hy
  exact hy

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension.isUnitIn_algebraMap_of_isUnitIn {y : D.H.K} (hy : IsUnitIn D.xm.η y) : IsUnitIn X.ξ (algebraMap D.H.K D.Hp.K y) :=
  ⟨algebraMap_mem_point X hy.1, fun h => hy.2.1 ((algebraMap D.H.K D.Hp.K).injective (by rw [h, map_zero])),
    by rw [← map_inv₀]; exact algebraMap_mem_point X hy.2.2⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension.isUnitIn_algebraMap_of_residueMap_ne_zero {y : D.xm.η} (hy : D.xm.ρ y ≠ 0) : IsUnitIn X.ξ (algebraMap D.H.K D.Hp.K y) := by
  have hu : IsUnitIn D.xm.η (y : D.H.K) := by
    by_contra h
    exact hy ((D.xm.ker y).2 h)
  exact isUnitIn_algebraMap_of_isUnitIn X hu

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension.isUnitIn_algebraMap_of_ne_zero (c : Λ) (hc : c ≠ 0) : IsUnitIn X.ξ (algebraMap Λ D.Hp.K c) := by
  have h1 : D.xm.ρ (algebraMap Λ D.xm.η c) ≠ 0 := by
    rw [AlgHom.commutes]
    exact fun h => hc ((FaithfulSMul.algebraMap_injective Λ (D.XT.KT D.j)) (by rw [h, map_zero]))
  have h2 : IsUnitIn X.ξ (algebraMap D.H.K D.Hp.K (algebraMap Λ D.H.K c)) := isUnitIn_algebraMap_of_residueMap_ne_zero X h1
  rwa [← IsScalarTower.algebraMap_apply] at h2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension.coordinate_mem_point (i : Fin (D.j + 1)) : D.torusCoordinates i ∈ X.ξ := by
  unfold DivisorConstructionData.torusCoordinates
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [Fin.snoc_last]
    exact X.ξT.1
  · rw [Fin.snoc_castSucc]
    exact algebraMap_mem_point X ((D.levelHypotheses.2.2.2.2.2.2.1 D.xm.η D.xm.mem i).1)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension
