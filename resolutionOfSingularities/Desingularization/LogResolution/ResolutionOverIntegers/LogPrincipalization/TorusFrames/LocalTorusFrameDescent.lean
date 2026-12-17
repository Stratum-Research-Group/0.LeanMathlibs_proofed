import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.TorusFrameDescentConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowupModelDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightZeroIdealOfGrading
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowupComapOfAdmissible
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdealProductAdmissibility
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.RadiusTorsorFrame
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
universe u

namespace TorusTowerExtension.NormalizedBlowupMonotonicity
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem normalizedBlowup_mono {W W' : PointSpace k K} (h : W ⊆ W') (J : IdealSheaf k K) : normalizedBlowup W J ⊆ normalizedBlowup W' J := by
  rintro R' ⟨R, hR, rest⟩
  exact ⟨R, h hR, rest⟩

theorem normalizedBlowup_empty (J : IdealSheaf k K) : normalizedBlowup (∅ : PointSpace k K) J = ∅ := by
  ext R'
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨R, hR, -⟩
  exact hR

theorem isOpenSubspace_trans {A B C : PointSpace k K} (hAB : IsOpenSubspace A B) (hBC : IsOpenSubspace B C) : IsOpenSubspace A C :=
  ⟨hAB.1.trans hBC.1, hAB.2⟩

end TorusTowerExtension.NormalizedBlowupMonotonicity

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
