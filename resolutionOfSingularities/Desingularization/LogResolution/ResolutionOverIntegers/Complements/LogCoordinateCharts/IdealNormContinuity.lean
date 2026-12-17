import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.DehomogenizedJacobian
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.IdealNormLowerBound
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem continuous_idealNorm {j : ℕ} (F : EquivariantBoundaryVariety k K j) (J : IdealSheaf k K) (h1 : IsCoherentIdeal F.X J) (h2 : IsCosupportedIn F.X J F.π) :
    @Continuous _ _ F.topology _ (idealNorm F.X J) :=
  letI := F.topology
  continuous_iInf_dom (i := ⟨J, h1, h2⟩) continuous_induced_dom

theorem isOpen_setOf_lt_idealNorm {j : ℕ} (F : EquivariantBoundaryVariety k K j) (J : IdealSheaf k K) (h1 : IsCoherentIdeal F.X J) (h2 : IsCosupportedIn F.X J F.π) (t : ℝ) :
    @IsOpen _ F.topology {w | t < idealNorm F.X J w} :=
  letI := F.topology
  isOpen_lt continuous_const (continuous_idealNorm F J h1 h2)

theorem isOpen_setOf_idealNorm_lt {j : ℕ} (F : EquivariantBoundaryVariety k K j) (J : IdealSheaf k K) (h1 : IsCoherentIdeal F.X J) (h2 : IsCosupportedIn F.X J F.π) (t : ℝ) :
    @IsOpen _ F.topology {w | idealNorm F.X J w < t} :=
  letI := F.topology
  isOpen_lt (continuous_idealNorm F J h1 h2) continuous_const

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.IdealNormLowerBound
