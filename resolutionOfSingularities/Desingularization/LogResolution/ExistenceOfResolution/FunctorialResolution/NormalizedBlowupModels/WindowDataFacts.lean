import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupModels.EffectiveCartierProducts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.CenterOfIdentity
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.DescentConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.ColoredRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.RegularLocalRingNormal
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupModels.WindowDataFacts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupModels.windowData_isNoetherian {p : ℕ} [Fact p.Prime] {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) : IsNoetherian X.V := by
  obtain ⟨-, hlft, hqc, -⟩ := X.crs
  have : LocallyOfFiniteType X.str := hlft
  have : QuasiCompact X.str := hqc
  have : IsLocallyNoetherian X.V := LocallyOfFiniteType.isLocallyNoetherian X.str
  have : CompactSpace X.V := QuasiCompact.compactSpace_of_compactSpace X.str
  exact {}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupModels.windowData_isReduced {p : ℕ} [Fact p.Prime] {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) : IsReduced X.V := by
  obtain ⟨-, -, -, -, hreg, -⟩ := X.crs
  have : ∀ x : X.V, IsDomain (X.V.presheaf.stalk x) := fun x => by
    have : IsRegularLocalRing (X.V.presheaf.stalk x) := hreg x
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.regularLocalRingIsNormalDomain _).1
  exact isReduced_of_isReduced_stalk _

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupModels.WindowDataFacts
