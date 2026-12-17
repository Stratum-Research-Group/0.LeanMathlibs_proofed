import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.DenseIsomorphismLocus
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.DimensionCondition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.Flatness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.Definitions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.RegularLocalRingNormal
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.DimensionBound
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.normalized_blowup_dimension_le (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.DimensionNonincreasingUnderBirationalMaps.{u}) (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.NormalizedBlowupDimensionLe.{u} p := by
  intro s X K _ W ν hν w
  obtain ⟨-, hlft, -, -, hreg, -⟩ := X.crs
  have : LocallyOfFiniteType X.str := hlft
  have : IsLocallyNoetherian X.V := LocallyOfFiniteType.isLocallyNoetherian X.str
  have : ∀ x : X.V, IsDomain (X.V.presheaf.stalk x) := fun x => by
    have : IsRegularLocalRing (X.V.presheaf.stalk x) := hreg x
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.regularLocalRingIsNormalDomain _).1
  have : IsReduced X.V := isReduced_of_isReduced_stalk _
  obtain ⟨D, hDd, hDi⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.exists_dense_open_stalkMap_isIso hν
  obtain ⟨B, b, ν', hb, hνb, hfin, hnorm, -⟩ := hν
  have : LocallyOfFiniteType b := _root_.Desingularization.Blowup.locallyOfFiniteType_of_isBlowupAlongIdealSheaf hb
  have hl : LocallyOfFiniteType ν := by rw [← hνb]; infer_instance
  exact (hD X.V W ν hl (fun w => (hnorm w).1) D hDd (fun w hw => (hDi w hw).1) w).trans
    (X.dim_le _)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.DimensionBound
