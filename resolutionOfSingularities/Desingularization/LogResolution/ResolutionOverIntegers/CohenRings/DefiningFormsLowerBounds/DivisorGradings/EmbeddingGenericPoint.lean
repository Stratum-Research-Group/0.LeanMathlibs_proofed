import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BaseDatum
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GeneratorLocalizationMemSpace
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GeneratorLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GenericTorsorPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NextFrameWithOrder
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.PointUnitsAlgebraMap
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.AwayCharts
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
variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ} {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DivisorConstructionData Λ p e t} {X : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension.GenericTorsorPoint D} {f : D.Hp.K} {hf : f ∈ X.ξ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension.exists_residueMap_comp_eq (x : D.S.e.η) : ∃ hx : (x : D.S.KY) ∈ D.ym.η, ∃ hy : D.ym.ρ ⟨x, hx⟩ ∈ D.xm.η,
    D.xm.ρ ⟨_, hy⟩ = D.XT.toLevelField D.j (D.S.e.ρ x) := D.levelHypotheses.2.2.2.2.2.2.2.1 x

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension.embeddingGenericPoint_le_genericPoint : D.S.e.η ≤ D.ym.η := fun x hx => (exists_residueMap_comp_eq ⟨x, hx⟩).1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension.residueMap_mem_genericPoint_of_mem {x : D.S.KY} (hx : x ∈ D.S.e.η) : D.ym.ρ ⟨x, embeddingGenericPoint_le_genericPoint hx⟩ ∈ D.xm.η :=
  (exists_residueMap_comp_eq ⟨x, hx⟩).2.1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension.isUnitIn_point_of_isUnitIn_embedding (X : GenericTorsorPoint D) {b : D.S.KY} (hb : IsUnitIn D.S.e.η b) :
    IsUnitIn X.ξ (algebraMap D.H.K D.Hp.K (D.ym.ρ ⟨b, embeddingGenericPoint_le_genericPoint hb.1⟩)) := by
  obtain ⟨_, hy, he⟩ := exists_residueMap_comp_eq ⟨b, hb.1⟩
  have he0 : D.S.e.ρ ⟨b, hb.1⟩ ≠ 0 := fun h => (D.S.e.ker _).1 h hb
  have : D.xm.ρ ⟨_, hy⟩ ≠ 0 := by rw [he]; exact (map_ne_zero _).2 he0
  exact isUnitIn_algebraMap_of_residueMap_ne_zero X this

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.TorsorPointExtension
