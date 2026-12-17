import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BaseDatum
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NormalizedClosureHomogeneousCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ResidueMapsPreserveWeights
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ResidueComposites
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.TowerResidueMapPieces
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.TowerResidueMapCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BlowupModelOfRadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NextFrameWithOrder
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.FiberResidueMap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NormalizedClosureMembership
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NormalizationOfAffineChartMap
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DominationNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.LocalSubalgebraPreimage
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BoundaryIdealLevelPullback
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NormalizationUnderMap
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.TorusGradingExtension end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.TorusGradingExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.NormalizedClosure end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.NormalizedClosure

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TowerResidueMap
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.TorusGradingExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.NormalizedClosure
universe u

variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ} [IsNoetherianRing Λ] {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorConstructionData Λ p e t} (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorPointData D)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TowerResidueMap.isUnitIn_iff_mem_of_one_mem_spanIn {K : Type u} [Field K] [Algebra Λ K] {R : Subalgebra Λ K} {m : K}
    (h : (1 : K) ∈ spanIn R {m}) : IsUnitIn R m ↔ m ∈ R := by
  refine ⟨fun h' => h'.1, fun hm => ?_⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h
  have hc' : (c : K) * m = 1 := hc
  have hne : m ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hc'
    exact zero_ne_one hc'
  refine ⟨hm, hne, ?_⟩
  have hinv : (c : K) = m⁻¹ := eq_inv_of_mul_eq_one_left hc'
  rw [← hinv]
  exact c.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TowerResidueMap.fiberResidueMap_algebraMap_mul_pow {q : D.H.K} (hq : q ∈ D.xm.η) (hmem : algebraMap D.H.K D.Hp.K q * D.Tp ^ D.S.radiusExponent ∈ P.ξ) :
    P.fiberResidueMap ⟨_, hmem⟩ = algebraMap (D.XT.KT D.j) (D.XT.KT (D.j + 1)) (D.xm.ρ ⟨q, hq⟩) * D.XT.T D.j ^ D.S.radiusExponent := by
  have e : (⟨_, hmem⟩ : P.ξ) = ⟨_, algebraMap_mem_fiberPoint P hq⟩ * ⟨D.Tp, P.ξT.1⟩ ^ D.S.radiusExponent := rfl
  rw [e, map_mul, map_pow, fiberResidueMap_torsorCoordinate]
  have h := residueComposites_eq P ⟨q, hq⟩
  rw [fiberComposite_apply] at h
  rw [h]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TowerResidueMap.towerResidueMap_div {a b : D.H.K} (ha : a ∈ D.xm.η) (hb : IsUnitIn D.xm.η b) (hab : a / b ∈ D.xm.η) :
    D.xm.ρ ⟨a / b, hab⟩ = D.xm.ρ ⟨a, ha⟩ / D.xm.ρ ⟨b, hb.1⟩ := by
  have e : (⟨a / b, hab⟩ : D.xm.η) = ⟨a, ha⟩ * ⟨b⁻¹, hb.2.2⟩ := Subtype.ext (div_eq_mul_inv a b)
  rw [e, map_mul, map_inv_of_isUnitIn D.xm.ρ hb, div_eq_mul_inv]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TowerResidueMap
