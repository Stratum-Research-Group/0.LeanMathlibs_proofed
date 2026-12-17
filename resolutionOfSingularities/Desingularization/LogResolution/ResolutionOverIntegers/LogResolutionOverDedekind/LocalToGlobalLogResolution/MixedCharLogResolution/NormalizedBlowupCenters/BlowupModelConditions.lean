import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.ToricResolutionFramework
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses
universe u
variable (k : Type u) [CommRing k]
def OpenSubspaceIsNormalVariety : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (V W : PointSpace k K),
  IsNormalVariety W → IsOpenSubspace V W → V.Nonempty → IsNormalVariety V
def InterOfCoveredByHomogeneousCharts : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (G : TorusGrading k K j) (V V' : PointSpace k K),
  G.IsCoveredByHomogeneousCharts V → G.IsCoveredByHomogeneousCharts V' → G.IsCoveredByHomogeneousCharts (V ∩ V')
def SpaceIsBlowupModel : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : EquivariantBoundaryVariety k K j), F.IsBlowupModel F.X
def BoundaryIdealPowLeAdmissibleIdeal : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : EquivariantBoundaryVariety k K j) J,
  F.IsAdmissibleIdeal F.X J → ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ R ∈ F.X, idealPow F.π M R ⊆ J R
def PullbackToOpenIsAdmissibleIdeal : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (F : EquivariantBoundaryVariety k K j) W V J,
  F.IsBlowupModel W → IsOpenSubspace V W → F.IsAdmissibleIdeal F.X J → F.IsAdmissibleIdeal V (pullback F.X J)
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses
